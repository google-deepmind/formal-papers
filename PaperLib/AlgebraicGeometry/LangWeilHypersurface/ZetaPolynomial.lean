module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldZeta
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# L-Polynomials, F. K. Schmidt's Theorem, and Power-Sum Weil Bounds

For an algebraic function field $F / k$ with finite exact constant field $k$ of cardinality $q$
and genus $g$, this file develops the rationality of the formal zeta series $Z_F(t)$, proves
F. K. Schmidt's theorem that $F / k$ admits a divisor of degree $1$, constructs the
$L$-polynomial $L_F(t) = (1 - t)(1 - q t) Z_F(t) \in \mathbb{Q}[t]$ of degree at most $2g$,
establishes the base-change power-sum formula
$N(F \cdot k_r) - (q^r + 1) = -\sum_{i} \alpha_i^r$, and proves the elementary power-sum
criterion deducing the Hasse--Weil bound $|N(F) - (q + 1)| \le 2 g \sqrt{q}$ from an asymptotic
two-sided point-count estimate along any arithmetic progression of constant-field extensions.

## Main definitions

* `TauCeti.minPosDegree`: the least positive divisor degree $\delta(F/k)$.
* `TauCeti.lPoly`: the $L$-polynomial $L_F(t) \in \mathbb{Q}[t]$.

## Main results

* `TauCeti.minPosDegree_eq_one`: F. K. Schmidt's theorem ($\delta(F/k) = 1$).
* `TauCeti.lPoly_toPowerSeries`: $L_F(t) = (1 - t)(1 - q t) Z_F(t)$ in $\mathbb{Q}\llbracket t
  \rrbracket$.
* `TauCeti.lPoly_natDegree_le`: $\deg L_F \le 2 g$.
* `TauCeti.norm_le_of_powerSum_bound`: elementary finite-geometric-sum power-sum criterion.
* `TauCeti.abs_rationalPlaceCount_sub_le_of_asymptotic`: Hasse--Weil bound from an asymptotic
  estimate on $N(F \cdot k_{s m})$.
-/

@[expose] public section

open scoped Polynomial

namespace TauCeti

open AlgebraicGeometry

universe u v

/-! ### 1. Least positive divisor degree and divisor-class counting -/

section ClassCounting

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

lemma exists_pos_divisor_degree (hF : IsFunctionField k F) :
    ∃ d : ℕ, 0 < d ∧ ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF, WeilDivisor.ofPoint P,
    Divisor.degree_ofPoint P⟩

/-- The least positive degree $\delta(F/k)$ of a divisor of $F / k$. -/
noncomputable def minPosDegree (hF : IsFunctionField k F) : ℕ := by
  classical
  exact Nat.find (exists_pos_divisor_degree hF)

theorem minPosDegree_pos (hF : IsFunctionField k F) : 0 < minPosDegree hF := by
  classical
  unfold minPosDegree
  exact (Nat.find_spec (exists_pos_divisor_degree hF)).1

theorem exists_degree_eq_minPosDegree (hF : IsFunctionField k F) :
    ∃ D : Divisor k F, Divisor.degree D = (minPosDegree hF : ℤ) := by
  classical
  unfold minPosDegree
  exact (Nat.find_spec (exists_pos_divisor_degree hF)).2

theorem minPosDegree_dvd_degree (hF : IsFunctionField k F) (D : Divisor k F) :
    (minPosDegree hF : ℤ) ∣ Divisor.degree D := by
  classical
  set δ := minPosDegree hF
  have hδpos : 0 < δ := minPosDegree_pos hF
  obtain ⟨D₀, hD₀⟩ := exists_degree_eq_minPosDegree hF
  set q : ℤ := Divisor.degree D / (δ : ℤ)
  set r : ℤ := Divisor.degree D % (δ : ℤ)
  have hdiv : (δ : ℤ) * q + r = Divisor.degree D := Int.mul_ediv_add_emod (Divisor.degree D) (δ : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hδpos.ne')
  have hrlt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hδpos)
  by_cases hrzero : r = 0
  · exact ⟨q, by omega⟩
  · exfalso
    have hrpos : 0 < r.toNat := by omega
    have hrltNat : r.toNat < δ := by omega
    have hdegSub : Divisor.degree (D - q • D₀) = (r.toNat : ℤ) := by
      rw [Divisor.degree_sub, Divisor.degree_zsmul, hD₀, mul_comm q (δ : ℤ)]
      omega
    have hrltFind : r.toNat < Nat.find (exists_pos_divisor_degree hF) := hrltNat
    exact Nat.find_min (exists_pos_divisor_degree hF) hrltFind ⟨hrpos, D - q • D₀, hdegSub⟩

theorem exists_degreeClass_eq_iff (hF : IsFunctionField k F) (n : ℤ) :
    (∃ c : (Place.orderSystem hF).ClassGroup, Divisor.degreeClass hF c = n) ↔
      (minPosDegree hF : ℤ) ∣ n := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [Divisor.degreeClass_divisorClass]
    exact minPosDegree_dvd_degree hF D
  · rintro ⟨m, rfl⟩
    obtain ⟨D₀, hD₀⟩ := exists_degree_eq_minPosDegree hF
    refine ⟨(Place.orderSystem hF).divisorClass (m • D₀), ?_⟩
    rw [Divisor.degreeClass_divisorClass, Divisor.degree_zsmul, hD₀, mul_comm]

/-- The Riemann--Roch dimension $\ell(c)$ of a divisor class $c$. -/
noncomputable def classDim (hF : IsFunctionField k F)
    (c : (Place.orderSystem hF).ClassGroup) : ℕ :=
  Divisor.dim ((Place.orderSystem hF).divisorClass_surjective c).choose

@[simp]
theorem classDim_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    classDim hF ((Place.orderSystem hF).divisorClass D) = Divisor.dim D := by
  dsimp [classDim]
  set D' := ((Place.orderSystem hF).divisorClass_surjective
    ((Place.orderSystem hF).divisorClass D)).choose
  have hD' : (Place.orderSystem hF).divisorClass D' = (Place.orderSystem hF).divisorClass D :=
    ((Place.orderSystem hF).divisorClass_surjective
      ((Place.orderSystem hF).divisorClass D)).choose_spec
  exact Divisor.dim_eq_of_linearlyEquivalent hF
    ((Place.orderSystem hF).divisorClass_eq_iff.mp hD')

/-- Every divisor class $c$ contains $(q^{\ell(c)} - 1) / (q - 1)$ effective divisors. -/
theorem card_sub_one_mul_effectiveInClass [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (c : (Place.orderSystem hF).ClassGroup) :
    (Nat.card k - 1) * {D : Divisor k F | 0 ≤ D ∧
        (Place.orderSystem hF).divisorClass D = c}.ncard =
      Nat.card k ^ classDim hF c - 1 := by
  classical
  obtain ⟨D₀, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [classDim_divisorClass]
  set E : Set (Divisor k F) :=
    {D : Divisor k F | 0 ≤ D ∧ (Place.orderSystem hF).divisorClass D =
      (Place.orderSystem hF).divisorClass D₀}
  have hEfin : E.Finite := by
    rcases lt_or_ge (Divisor.degree D₀) 0 with hneg | hnonneg
    · have hempty : E = ∅ := by
        ext D
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hcl⟩
        have hdeg : Divisor.degree D = Divisor.degree D₀ := by
          have := congrArg (Divisor.degreeClass hF) hcl
          rwa [Divisor.degreeClass_divisorClass, Divisor.degreeClass_divisorClass] at this
        have hge := Divisor.degree_nonneg h0
        omega
      rw [hempty]
      exact Set.finite_empty
    · refine (finite_effectiveDivisors hF (Divisor.degree D₀).toNat).subset ?_
      rintro D ⟨h0, hcl⟩
      have hdeg : Divisor.degree D = Divisor.degree D₀ := by
        have := congrArg (Divisor.degreeClass hF) hcl
        rwa [Divisor.degreeClass_divisorClass, Divisor.degreeClass_divisorClass] at this
      exact ⟨h0, by rw [hdeg, Int.toNat_of_nonneg hnonneg]⟩
  have _ : FiniteDimensional k (riemannRochSpace D₀) := finiteDimensional_riemannRochSpace hF D₀
  have _ : Finite (riemannRochSpace D₀) := Module.finite_of_finite k
  let _ := Fintype.ofFinite (riemannRochSpace D₀)
  let _ := Fintype.ofFinite k
  set Lnz : Finset (riemannRochSpace D₀) := Finset.univ.filter fun z ↦ (z : F) ≠ 0
  have hLnz_card : Lnz.card = Nat.card k ^ Divisor.dim D₀ - 1 := by
    have h0mem : (0 : riemannRochSpace D₀) ∈ (Finset.univ : Finset (riemannRochSpace D₀)) :=
      Finset.mem_univ _
    have hLnz_eq : Lnz = Finset.univ.erase (0 : riemannRochSpace D₀) := by
      ext z
      simp only [Lnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Subtype.ext_iff, ZeroMemClass.coe_zero, and_true]
    rw [hLnz_eq, Finset.card_erase_of_mem h0mem, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := k), Divisor.dim_def]
  let φ : riemannRochSpace D₀ → Divisor k F := fun z ↦
    if hz : (z : F) = 0 then 0 else Divisor.principal hF (Units.mk0 (z : F) hz) + D₀
  have hφ_ne : ∀ (z : riemannRochSpace D₀) (hz0 : (z : F) ≠ 0),
      φ z = Divisor.principal hF (Units.mk0 (z : F) hz0) + D₀ := fun z hz0 ↦ by
    dsimp only [φ]
    simp [hz0]
  have hmaps : ∀ z ∈ Lnz, φ z ∈ hEfin.toFinset := by
    intro z hz
    have hz0 : (z : F) ≠ 0 := (Finset.mem_filter.mp hz).2
    rw [hEfin.mem_toFinset]
    change 0 ≤ φ z ∧ (Place.orderSystem hF).divisorClass (φ z) =
      (Place.orderSystem hF).divisorClass D₀
    rw [hφ_ne z hz0]
    refine ⟨(mem_riemannRochSpace_units_iff hF (z := Units.mk0 (z : F) hz0)).mp z.property, ?_⟩
    rw [map_add, (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨Units.mk0 (z : F) hz0, rfl⟩, zero_add]
  have hfib_card : ∀ D ∈ hEfin.toFinset, (Lnz.filter fun z ↦ φ z = D).card = Nat.card k - 1 := by
    intro D hD
    have hDm := hEfin.mem_toFinset.mp hD
    have hlin : (Place.orderSystem hF).LinearlyEquivalent D D₀ :=
      (Place.orderSystem hF).divisorClass_eq_iff.mp hDm.2
    obtain ⟨u, hu⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin
    have hu_mem : (u : F) ∈ riemannRochSpace D₀ := by
      rw [mem_riemannRochSpace_units_iff hF, hu, sub_add_cancel]
      exact hDm.1
    set z₀ : riemannRochSpace D₀ := ⟨(u : F), hu_mem⟩
    have hcoe_smul : ∀ a : k, ((a • z₀ : riemannRochSpace D₀) : F) = algebraMap k F a * (u : F) :=
      fun a ↦ Algebra.smul_def a (u : F)
    set knz : Finset k := Finset.univ.erase (0 : k)
    have hknz_card : knz.card = Nat.card k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card]
    rw [← hknz_card]
    refine (Finset.card_bij (fun a _ ↦ a • z₀) ?_ ?_ ?_).symm
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have haz0 : ((a • z₀ : riemannRochSpace D₀) : F) ≠ 0 := by
        rw [hcoe_smul a]
        exact mul_ne_zero ((map_ne_zero (algebraMap k F)).mpr ha0) (Units.ne_zero u)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz0⟩, ?_⟩
      rw [hφ_ne (a • z₀) haz0]
      have hunit : Units.mk0 ((a • z₀ : riemannRochSpace D₀) : F) haz0 =
          Units.mk0 (algebraMap k F a) ((map_ne_zero (algebraMap k F)).mpr ha0) * u := by
        ext
        exact hcoe_smul a
      rw [hunit, Divisor.principal_mul,
        (Divisor.principal_eq_zero_iff hF hex _).mpr ⟨a, rfl⟩, zero_add, hu, sub_add_cancel]
    · intro a₁ _ a₂ _ heq
      have hval : algebraMap k F a₁ * (u : F) = algebraMap k F a₂ * (u : F) := by
        rw [← hcoe_smul a₁, ← hcoe_smul a₂]
        exact congrArg Subtype.val heq
      exact (algebraMap k F).injective (mul_right_cancel₀ (Units.ne_zero u) hval)
    · intro z hz
      rw [Finset.mem_filter] at hz
      have hz0 : (z : F) ≠ 0 := (Finset.mem_filter.mp hz.1).2
      have hφz : Divisor.principal hF (Units.mk0 (z : F) hz0) + D₀ = D := by
        rw [← hφ_ne z hz0]
        exact hz.2
      have hquot : Divisor.principal hF (Units.mk0 (z : F) hz0 * u⁻¹) = 0 := by
        rw [Divisor.principal_mul, Divisor.principal_inv, hu]
        have h1 : Divisor.principal hF (Units.mk0 (z : F) hz0) = D - D₀ := eq_sub_of_add_eq hφz
        rw [h1]
        abel
      obtain ⟨a, ha⟩ := (Divisor.principal_eq_zero_iff hF hex _).mp hquot
      have haz : algebraMap k F a * (u : F) = (z : F) := by
        have : algebraMap k F a = (z : F) * ((u⁻¹ : Fˣ) : F) := ha
        rw [this, mul_assoc, Units.inv_mul, mul_one]
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul] at haz
        exact hz0 haz.symm
      refine ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, Subtype.ext ?_⟩
      rw [hcoe_smul a, haz]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := Lnz) (t := hEfin.toFinset) (g := φ)
  have hfilt : Lnz.filter (fun z ↦ φ z ∈ hEfin.toFinset) = Lnz := Finset.filter_true_of_mem hmaps
  rw [hfilt, hLnz_card] at hsum
  rw [Set.ncard_eq_toFinset_card _ hEfin, ← hsum]
  trans ∑ _D ∈ hEfin.toFinset, (Nat.card k - 1)
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · exact Finset.sum_congr rfl fun D hD ↦ (hfib_card D hD).symm

/-- Summing effective divisors of degree $n$ over all divisor classes of degree $n$. -/
theorem card_sub_one_mul_effectiveDivisorCount [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (n : ℕ) :
    ((Nat.card k : ℚ) - 1) * (effectiveDivisorCount hF n : ℚ) =
      ∑ c ∈ (Divisor.finite_preimage_degreeClass_singleton hF
          (Divisor.finite_ker_degreeClass hF) (n : ℤ)).toFinset,
        ((Nat.card k : ℚ) ^ classDim hF c - 1) := by
  classical
  set hCfin := Divisor.finite_preimage_degreeClass_singleton hF
    (Divisor.finite_ker_degreeClass hF) (n : ℤ)
  set C : Finset (Place.orderSystem hF).ClassGroup := hCfin.toFinset
  set hEfin := finite_effectiveDivisors hF n
  set E : Finset (Divisor k F) := hEfin.toFinset
  have hmaps : ∀ D ∈ E, (Place.orderSystem hF).divisorClass D ∈ C := by
    intro D hD
    have hDm := hEfin.mem_toFinset.mp hD
    rw [hCfin.mem_toFinset]
    change Divisor.degreeClass hF ((Place.orderSystem hF).divisorClass D) = (n : ℤ)
    rw [Divisor.degreeClass_divisorClass, hDm.2]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := E) (t := C)
    (g := (Place.orderSystem hF).divisorClass)
  have hfilt : E.filter (fun D ↦ (Place.orderSystem hF).divisorClass D ∈ C) = E :=
    Finset.filter_true_of_mem hmaps
  rw [hfilt] at hsum
  have hAn : effectiveDivisorCount hF n =
      ∑ c ∈ C, (E.filter fun D ↦ (Place.orderSystem hF).divisorClass D = c).card := by
    rw [effectiveDivisorCount_def, Set.ncard_eq_toFinset_card _ hEfin, ← hsum]
  have hq1 : 1 ≤ Nat.card k := Nat.one_le_of_lt Finite.one_lt_card
  have hnat : (Nat.card k - 1) * effectiveDivisorCount hF n =
      ∑ c ∈ C, (Nat.card k ^ classDim hF c - 1) := by
    rw [hAn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hEqSet : (E.filter fun D ↦ (Place.orderSystem hF).divisorClass D = c : Set (Divisor k F)) =
        {D : Divisor k F | 0 ≤ D ∧ (Place.orderSystem hF).divisorClass D = c} := by
      ext D
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hDE, hcl⟩
        exact ⟨(hEfin.mem_toFinset.mp hDE).1, hcl⟩
      · rintro ⟨h0, hcl⟩
        refine ⟨hEfin.mem_toFinset.mpr ⟨h0, ?_⟩, hcl⟩
        have hcdeg : Divisor.degreeClass hF c = (n : ℤ) := hCfin.mem_toFinset.mp hc
        rw [← Divisor.degreeClass_divisorClass hF D, hcl, hcdeg]
    rw [← Set.ncard_coe_finset, hEqSet]
    exact card_sub_one_mul_effectiveInClass hF hex c
  have hqcast := congrArg (Nat.cast (R := ℚ)) hnat
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_sum] at hqcast
  rw [hqcast]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpow1 : 1 ≤ Nat.card k ^ classDim hF c := Nat.one_le_pow _ _ Nat.card_pos
  rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]

/-- Every nonempty degree fibre in $\mathrm{Cl}(F)$ has cardinality $h_F$. -/
theorem card_degreeClass_fiber [Finite k] (hF : IsFunctionField k F) (n : ℤ) :
    (Divisor.finite_preimage_degreeClass_singleton hF
      (Divisor.finite_ker_degreeClass hF) n).toFinset.card =
      if (minPosDegree hF : ℤ) ∣ n then Divisor.classNumber hF else 0 := by
  classical
  set hCfin := Divisor.finite_preimage_degreeClass_singleton hF
    (Divisor.finite_ker_degreeClass hF) n
  split_ifs with hdvd
  · obtain ⟨c₀, hc₀⟩ := (exists_degreeClass_eq_iff hF n).mpr hdvd
    have hpre : ⇑(Divisor.degreeClass hF) ⁻¹' {n} =
        ⇑(Divisor.degreeClass hF) ⁻¹' {Divisor.degreeClass hF c₀} := by rw [hc₀]
    have hcard : Nat.card (⇑(Divisor.degreeClass hF) ⁻¹' {Divisor.degreeClass hF c₀} : Set _) =
        Nat.card (Divisor.degreeClass hF).ker :=
      Nat.card_congr ((Divisor.degreeClass hF).fiberEquivKer c₀)
    rw [Divisor.classNumber_def, ← hcard, Nat.card_coe_set_eq, ← hpre,
      Set.ncard_eq_toFinset_card _ hCfin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact hdvd ((exists_degreeClass_eq_iff hF n).mp ⟨c, hCfin.mem_toFinset.mp hc⟩)

/-- For every degree $n \ge 2g - 1$, Riemann--Roch determines $A_n$ explicitly. -/
theorem effectiveDivisorCount_of_ge_two_mul_genus_sub_one [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {n : ℕ} (hn : (2 * genus k F : ℤ) - 1 ≤ (n : ℤ)) :
    (effectiveDivisorCount hF n : ℚ) =
      if minPosDegree hF ∣ n then
        (Divisor.classNumber hF : ℚ) *
          ((Nat.card k : ℚ) ^ ((n : ℤ) + 1 - genus k F) - 1) / ((Nat.card k : ℚ) - 1)
      else 0 := by
  classical
  have hqgt : (1 : ℚ) < (Nat.card k : ℚ) := by exact_mod_cast Finite.one_lt_card (α := k)
  have hqsub : (Nat.card k : ℚ) - 1 ≠ 0 := by linarith
  have hsum := card_sub_one_mul_effectiveDivisorCount hF hex n
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hdegW : Divisor.degree W = 2 * genus k F - 2 := hW.degree_eq hF hex
  set hCfin := Divisor.finite_preimage_degreeClass_singleton hF
    (Divisor.finite_ker_degreeClass hF) (n : ℤ)
  have hdim_const : ∀ c ∈ hCfin.toFinset,
      (classDim hF c : ℤ) = (n : ℤ) + 1 - genus k F := by
    intro c hc
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [classDim_divisorClass]
    have hdegD : Divisor.degree D = (n : ℤ) := by
      have := hCfin.mem_toFinset.mp hc
      rwa [Set.mem_preimage, Set.mem_singleton_iff, Divisor.degreeClass_divisorClass] at this
    have hRR := (Divisor.isRiemannRochDivisor_iff.mp hW) D
    have hneg : Divisor.degree (W - D) < 0 := by
      rw [Divisor.degree_sub, hdegW, hdegD]
      omega
    have hvan : Divisor.dim (W - D) = 0 := by
      by_contra hne
      have hpos : 1 ≤ Divisor.dim (W - D) := Nat.pos_of_ne_zero hne
      obtain ⟨D', hD'0, hlin⟩ :=
        (riemannRochSpace_ne_bot_iff hF).mp
          ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hpos)
      have hdegEq : Divisor.degree (W - D) = Divisor.degree D' := by
        obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin
        have := congrArg Divisor.degree hz
        rw [Divisor.degree_principal, Divisor.degree_sub] at this
        omega
      have := Divisor.degree_nonneg hD'0
      omega
    rw [hdegD, hvan, Nat.cast_zero, add_zero] at hRR
    exact hRR
  have hpow_const : ∀ c ∈ hCfin.toFinset,
      (Nat.card k : ℚ) ^ classDim hF c = (Nat.card k : ℚ) ^ ((n : ℤ) + 1 - genus k F) := by
    intro c hc
    rw [← zpow_natCast, hdim_const c hc]
  have hsum_eval :
      ∑ c ∈ hCfin.toFinset, ((Nat.card k : ℚ) ^ classDim hF c - 1) =
        (hCfin.toFinset.card : ℚ) * ((Nat.card k : ℚ) ^ ((n : ℤ) + 1 - genus k F) - 1) := by
    trans ∑ _c ∈ hCfin.toFinset, ((Nat.card k : ℚ) ^ ((n : ℤ) + 1 - genus k F) - 1)
    · exact Finset.sum_congr rfl fun c hc ↦ by rw [hpow_const c hc]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eval, card_degreeClass_fiber hF (n : ℤ)] at hsum
  by_cases hdvd : minPosDegree hF ∣ n
  · have hdvdZ : (minPosDegree hF : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hdvd
    simp only [hdvd, hdvdZ, ↓reduceIte] at hsum ⊢
    exact eq_div_of_mul_eq hqsub (by rw [mul_comm, hsum])
  · have hdvdZ : ¬ (minPosDegree hF : ℤ) ∣ (n : ℤ) := mt Int.ofNat_dvd.mp hdvd
    simp only [hdvd, hdvdZ, ↓reduceIte, Nat.cast_zero, zero_mul] at hsum ⊢
    exact (mul_eq_zero.mp hsum).resolve_left hqsub

end ClassCounting

/-! ### 2. Rationality of $Z_F(t)$, F. K. Schmidt's theorem, and $L_F(t)$ -/

section LPoly

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma coeToPowerSeries_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : R[X]) :
    Polynomial.coeToPowerSeries.ringHom (p.map f) =
      PowerSeries.map f (Polynomial.coeToPowerSeries.ringHom p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    ext m
    simp [PowerSeries.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
      PowerSeries.coeff_monomial, apply_ite f]

private lemma rescale_C {R : Type*} [CommRing R] (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private lemma rescale_coeToPowerSeries {R : Type*} [CommRing R] (c : R) (p : R[X]) :
    PowerSeries.rescale c (Polynomial.coeToPowerSeries.ringHom p) =
      Polynomial.coeToPowerSeries.ringHom (p.comp (Polynomial.C c * Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X, rescale_C, PowerSeries.rescale_X]

private lemma expand_coeToPowerSeries {R : Type*} [CommRing R] {r : ℕ} (hr : r ≠ 0) (p : R[X]) :
    PowerSeries.expand r hr (Polynomial.coeToPowerSeries.ringHom p) =
      Polynomial.coeToPowerSeries.ringHom (p.comp (Polynomial.X ^ r)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X, PowerSeries.expand_C, PowerSeries.expand_X]

private lemma one_sub_C_mul_X_pow_mul_rescale_geomSeries {d : ℕ} (hd : 0 < d) (c : ℚ) :
    (1 - PowerSeries.C (c ^ d) * (PowerSeries.X : PowerSeries ℚ) ^ d) *
      PowerSeries.rescale c (geomSeries d) = 1 := by
  have h := congrArg (PowerSeries.rescale c) (one_sub_X_pow_mul_geomSeries hd)
  rw [map_mul, map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow] at h
  exact h

/-- Explicit numerator polynomial $P_\delta(X) \in \mathbb{Q}[X]$ satisfying
$P_\delta(X) = (1 - X^\delta)(1 - q^\delta X^\delta) Z_F(X)$ in $\mathbb{Q}\llbracket X \rrbracket$,
together with its value at any $\delta$-th root of unity. -/
noncomputable def rawNumeratorPoly (hF : IsFunctionField k F) : ℚ[X] :=
  let q : ℚ := (Nat.card k : ℚ)
  let h : ℚ := (Divisor.classNumber hF : ℚ)
  let g : ℕ := genus k F
  let δ : ℕ := minPosDegree hF
  let S : ℕ → ℚ := fun n ↦
    if δ ∣ n then h * (q ^ ((n : ℤ) + 1 - g) - 1) / (q - 1) else 0
  let U : ℚ[X] := ∑ n ∈ Finset.range (2 * g - 1),
    Polynomial.C ((effectiveDivisorCount hF n : ℚ) - S n) * Polynomial.X ^ n
  (1 - Polynomial.X ^ δ) * (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) * U +
    Polynomial.C (h / (q - 1)) *
      (Polynomial.C (q ^ (1 - (g : ℤ))) * (1 - Polynomial.X ^ δ) -
        (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ))

theorem rawNumeratorPoly_toPowerSeries [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    Polynomial.coeToPowerSeries.ringHom (rawNumeratorPoly hF) =
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ minPosDegree hF) *
        (1 - PowerSeries.C ((Nat.card k : ℚ) ^ minPosDegree hF) *
          (PowerSeries.X : PowerSeries ℚ) ^ minPosDegree hF) * formalZetaSeries hF := by
  set q : ℚ := (Nat.card k : ℚ)
  set h : ℚ := (Divisor.classNumber hF : ℚ)
  set g : ℕ := genus k F
  set δ : ℕ := minPosDegree hF
  have hδpos : 0 < δ := minPosDegree_pos hF
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne'
  have hqsub : q - 1 ≠ 0 := by
    have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr (Finite.one_lt_card (α := k))
    linarith
  set S : ℕ → ℚ := fun n ↦ if δ ∣ n then h * (q ^ ((n : ℤ) + 1 - g) - 1) / (q - 1) else 0
  set U : ℚ[X] := ∑ n ∈ Finset.range (2 * g - 1),
    Polynomial.C ((effectiveDivisorCount hF n : ℚ) - S n) * Polynomial.X ^ n
  have htail : formalZetaSeries hF - Polynomial.coeToPowerSeries.ringHom U =
      PowerSeries.C (h / (q - 1)) *
        (PowerSeries.C (q ^ (1 - (g : ℤ))) * PowerSeries.rescale q (geomSeries δ) -
          geomSeries δ) := by
    ext n
    rw [map_sub, coeff_formalZetaSeries, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, coeff_geomSeries]
    have hUcoeff : U.coeff n =
        if n < 2 * g - 1 then (effectiveDivisorCount hF n : ℚ) - S n else 0 := by
      dsimp only [U]
      change (Polynomial.lcoeff ℚ n) _ = _
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hn : n < 2 * g - 1
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hbn; simp [hbn.symm]
        · intro hmem; exact (hmem (Finset.mem_range.mpr hn)).elim
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hblt : b < 2 * g - 1 := Finset.mem_range.mp hb
        have hne : n ≠ b := by omega
        simp [hne]
    rw [hUcoeff]
    have hSn : (effectiveDivisorCount hF n : ℚ) -
        (if n < 2 * g - 1 then (effectiveDivisorCount hF n : ℚ) - S n else 0) = S n := by
      split_ifs with hn
      · ring
      · rw [sub_zero]
        exact effectiveDivisorCount_of_ge_two_mul_genus_sub_one hF hex (by omega)
    rw [hSn]
    dsimp only [S]
    split_ifs with hdvd
    · have hzpow : q ^ (1 - (g : ℤ)) * q ^ n = q ^ ((n : ℤ) + 1 - g) := by
        rw [← zpow_natCast q n, ← zpow_add₀ hq0]
        congr 1
        omega
      rw [mul_one, hzpow]
      ring
    · simp
  set A : PowerSeries ℚ := 1 - (PowerSeries.X : PowerSeries ℚ) ^ δ
  set B : PowerSeries ℚ := 1 - PowerSeries.C (q ^ δ) * (PowerSeries.X : PowerSeries ℚ) ^ δ
  have hA : A * geomSeries δ = 1 := one_sub_X_pow_mul_geomSeries hδpos
  have hB : B * PowerSeries.rescale q (geomSeries δ) = 1 :=
    one_sub_C_mul_X_pow_mul_rescale_geomSeries hδpos q
  have hmul : A * B * (formalZetaSeries hF - Polynomial.coeToPowerSeries.ringHom U) =
      PowerSeries.C (h / (q - 1)) * (PowerSeries.C (q ^ (1 - (g : ℤ))) * A - B) := by
    rw [htail]
    calc A * B * (PowerSeries.C (h / (q - 1)) *
            (PowerSeries.C (q ^ (1 - (g : ℤ))) * PowerSeries.rescale q (geomSeries δ) -
              geomSeries δ))
        = PowerSeries.C (h / (q - 1)) *
            (PowerSeries.C (q ^ (1 - (g : ℤ))) * A * (B * PowerSeries.rescale q (geomSeries δ)) -
              B * (A * geomSeries δ)) := by ring
      _ = PowerSeries.C (h / (q - 1)) * (PowerSeries.C (q ^ (1 - (g : ℤ))) * A - B) := by
            rw [hA, hB, mul_one, mul_one]
  have hraw_def : rawNumeratorPoly hF =
      (1 - Polynomial.X ^ δ) * (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) * U +
        Polynomial.C (h / (q - 1)) *
          (Polynomial.C (q ^ (1 - (g : ℤ))) * (1 - Polynomial.X ^ δ) -
            (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ)) := rfl
  have hraw : Polynomial.coeToPowerSeries.ringHom (rawNumeratorPoly hF) =
      A * B * Polynomial.coeToPowerSeries.ringHom U +
        PowerSeries.C (h / (q - 1)) * (PowerSeries.C (q ^ (1 - (g : ℤ))) * A - B) := by
    rw [hraw_def]
    dsimp only [A, B]
    simp only [map_add, map_mul, map_sub, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [hraw, ← hmul]
  ring

theorem eval_rawNumeratorPoly_of_pow_eq_one (hF : IsFunctionField k F)
    {z : ℂ} (hz : z ^ minPosDegree hF = 1) :
    ((rawNumeratorPoly hF).map (algebraMap ℚ ℂ)).eval z =
      (Divisor.classNumber hF : ℂ) * (((Nat.card k : ℂ) ^ minPosDegree hF - 1) /
        ((Nat.card k : ℂ) - 1)) := by
  dsimp only [rawNumeratorPoly]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hz, sub_self, zero_mul, mul_zero,
    zero_add, zero_sub]
  simp only [map_div₀, map_sub, map_one, map_natCast, map_pow]
  ring

/-- **F. K. Schmidt's theorem**: every algebraic function field over a finite exact constant field
admits a divisor of degree $1$. -/
theorem minPosDegree_eq_one [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : minPosDegree hF = 1 := by
  set δ := minPosDegree hF
  have hδpos : 0 < δ := minPosDegree_pos hF
  by_contra hne1
  have hδge2 : 2 ≤ δ := by omega
  obtain ⟨F', k', hfin, hnorm, hsep, hrank, hcardk', hcomp⟩ :=
    exists_constantExtension_finrank_eq (k := k) F δ hδpos
  have _ : FiniteDimensional k k' := hfin
  have _ : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have _ : Finite k' := Module.finite_of_finite k
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top hcomp
  set δ' := minPosDegree hF'
  have hδ'pos : 0 < δ' := minPosDegree_pos hF'
  set q : ℂ := (Nat.card k : ℂ)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / δ)
  have hω : IsPrimitiveRoot ω δ := Complex.isPrimitiveRoot_exp δ hδpos.ne'
  set P : ℂ[X] := (rawNumeratorPoly hF).map (algebraMap ℚ ℂ)
  set P' : ℂ[X] := (rawNumeratorPoly hF').map (algebraMap ℚ ℂ)
  set Z : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF)
  set Z' : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF')
  have hP_ps : Polynomial.coeToPowerSeries.ringHom P =
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ δ) *
        (1 - PowerSeries.C (q ^ δ) * (PowerSeries.X : PowerSeries ℂ) ^ δ) * Z := by
    have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (rawNumeratorPoly_toPowerSeries hF hex)
    rw [← coeToPowerSeries_map] at h1
    simpa only [P, Z, q, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      map_natCast] using h1
  have hP'_ps : Polynomial.coeToPowerSeries.ringHom P' =
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ δ') *
        (1 - PowerSeries.C (q ^ (δ * δ')) * (PowerSeries.X : PowerSeries ℂ) ^ δ') * Z' := by
    have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
      (rawNumeratorPoly_toPowerSeries hF' hex')
    rw [← coeToPowerSeries_map] at h1
    have hq' : (PowerSeries.C (algebraMap ℚ ℂ (Nat.card k' : ℚ)) : PowerSeries ℂ) ^ δ' =
        PowerSeries.C (q ^ (δ * δ')) := by
      rw [← map_pow, ← map_pow, map_pow, map_natCast, hcardk', Nat.cast_pow, ← pow_mul]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C] at h1
    change Polynomial.coeToPowerSeries.ringHom P' =
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ δ') *
        (1 - (PowerSeries.C (algebraMap ℚ ℂ (Nat.card k' : ℚ)) : PowerSeries ℂ) ^ δ' *
          (PowerSeries.X : PowerSeries ℂ) ^ δ') * Z' at h1
    rw [hq'] at h1
    exact h1
  have hexp_eq : PowerSeries.expand δ hδpos.ne' Z' =
      ∏ j : Fin δ, PowerSeries.rescale (ω ^ (j : ℕ)) Z := by
    have h := expand_zetaSeries_eq_prod_rescale hF hex hcomp
    have hprod : ∏ j : Fin (Module.finrank k k'), PowerSeries.rescale
        (Complex.exp (2 * Real.pi * Complex.I / (Module.finrank k k' : ℕ)) ^ (j : ℕ)) Z =
        ∏ j : Fin δ, PowerSeries.rescale (ω ^ (j : ℕ)) Z := by
      refine Fintype.prod_equiv (finCongr hrank) _ _ fun j ↦ ?_
      simp [ω, hrank]
    rw [← hprod]
    simpa only [hrank, Z, Z'] using h
  have hP'_exp : Polynomial.coeToPowerSeries.ringHom (P'.comp (Polynomial.X ^ δ)) =
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ (δ * δ')) *
        (1 - PowerSeries.C (q ^ (δ * δ')) * (PowerSeries.X : PowerSeries ℂ) ^ (δ * δ')) *
        PowerSeries.expand δ hδpos.ne' Z' := by
    rw [← expand_coeToPowerSeries hδpos.ne', hP'_ps]
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, PowerSeries.expand_C,
      ← pow_mul]
  have hP_prod : Polynomial.coeToPowerSeries.ringHom
      (∏ j : Fin δ, P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X)) =
      (1 - (PowerSeries.X : PowerSeries ℂ) ^ δ) ^ δ *
        (1 - PowerSeries.C (q ^ δ) * (PowerSeries.X : PowerSeries ℂ) ^ δ) ^ δ *
        ∏ j : Fin δ, PowerSeries.rescale (ω ^ (j : ℕ)) Z := by
    rw [map_prod]
    have hterm : ∀ j : Fin δ,
        Polynomial.coeToPowerSeries.ringHom (P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X)) =
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ δ) *
            (1 - PowerSeries.C (q ^ δ) * (PowerSeries.X : PowerSeries ℂ) ^ δ) *
            PowerSeries.rescale (ω ^ (j : ℕ)) Z := fun j ↦ by
      rw [← rescale_coeToPowerSeries, hP_ps]
      simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.rescale_X, rescale_C]
      have hωpow : (PowerSeries.C (ω ^ (j : ℕ)) * (PowerSeries.X : PowerSeries ℂ)) ^ δ =
          (PowerSeries.X : PowerSeries ℂ) ^ δ := by
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hω.pow_eq_one, one_pow,
          map_one, one_mul]
      rw [← map_pow, ← map_pow, hωpow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpoly_eq :
      P'.comp (Polynomial.X ^ δ) *
        ((1 - Polynomial.X ^ δ) ^ δ * (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) ^ δ) =
      (1 - Polynomial.X ^ (δ * δ')) *
        (1 - Polynomial.C (q ^ (δ * δ')) * Polynomial.X ^ (δ * δ')) *
        ∏ j : Fin δ, P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) := by
    apply Polynomial.coe_injective
    change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
    rw [map_mul, map_mul, map_mul, hP'_exp, hP_prod, hexp_eq]
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, Polynomial.coe_C]
    simp only [← map_pow]
    ring
  have hgeom : ∀ m : ℕ, (1 - (Polynomial.X : ℂ[X]) ^ m) =
      (1 - Polynomial.X) * ∑ i ∈ Finset.range m, Polynomial.X ^ i := fun m ↦ by
    have := geom_sum_mul (Polynomial.X : ℂ[X]) m
    linear_combination this
  have hfactor : (1 - (Polynomial.X : ℂ[X]) ^ δ) ^ δ =
      (1 - Polynomial.X) * ((1 - Polynomial.X) ^ (δ - 1) *
        (∑ i ∈ Finset.range δ, Polynomial.X ^ i) ^ δ) := by
    rw [hgeom δ, mul_pow]
    have hsplit : (1 - (Polynomial.X : ℂ[X])) ^ δ =
        (1 - Polynomial.X) * (1 - Polynomial.X) ^ (δ - 1) := by
      conv_lhs => rw [show δ = 1 + (δ - 1) by omega, pow_add, pow_one]
    rw [hsplit]
    ring
  have hcancel_mul : (1 - (Polynomial.X : ℂ[X])) *
      (P'.comp (Polynomial.X ^ δ) * (1 - Polynomial.X) ^ (δ - 1) *
        (∑ i ∈ Finset.range δ, Polynomial.X ^ i) ^ δ *
        (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) ^ δ) =
      (1 - (Polynomial.X : ℂ[X])) *
        ((∑ i ∈ Finset.range (δ * δ'), Polynomial.X ^ i) *
          (1 - Polynomial.C (q ^ (δ * δ')) * Polynomial.X ^ (δ * δ')) *
          ∏ j : Fin δ, P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X)) := by
    calc (1 - Polynomial.X) * _
        = P'.comp (Polynomial.X ^ δ) *
            ((1 - Polynomial.X) * ((1 - Polynomial.X) ^ (δ - 1) *
              (∑ i ∈ Finset.range δ, Polynomial.X ^ i) ^ δ) *
              (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) ^ δ) := by ring
      _ = P'.comp (Polynomial.X ^ δ) *
            ((1 - Polynomial.X ^ δ) ^ δ *
              (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) ^ δ) := by rw [← hfactor]
      _ = (1 - Polynomial.X ^ (δ * δ')) *
            (1 - Polynomial.C (q ^ (δ * δ')) * Polynomial.X ^ (δ * δ')) *
            ∏ j : Fin δ, P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) := hpoly_eq
      _ = _ := by rw [hgeom (δ * δ')]; ring
  have h1subX : (1 - (Polynomial.X : ℂ[X])) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hcancelled := mul_left_cancel₀ h1subX hcancel_mul
  have heval1 := congrArg (Polynomial.eval (1 : ℂ)) hcancelled
  have hLHS0 : Polynomial.eval (1 : ℂ)
      (P'.comp (Polynomial.X ^ δ) * (1 - Polynomial.X) ^ (δ - 1) *
        (∑ i ∈ Finset.range δ, Polynomial.X ^ i) ^ δ *
        (1 - Polynomial.C (q ^ δ) * Polynomial.X ^ δ) ^ δ) = 0 := by
    simp [zero_pow (by omega : δ - 1 ≠ 0)]
  rw [hLHS0] at heval1
  have hRHS_ne : Polynomial.eval (1 : ℂ)
      ((∑ i ∈ Finset.range (δ * δ'), Polynomial.X ^ i) *
        (1 - Polynomial.C (q ^ (δ * δ')) * Polynomial.X ^ (δ * δ')) *
        ∏ j : Fin δ, P.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X)) ≠ 0 := by
    change (Polynomial.evalRingHom (1 : ℂ)) _ ≠ 0
    simp only [map_mul, map_sum, map_pow, map_sub, map_one, map_prod,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Nat.cast_ne_zero.mpr (Nat.mul_pos hδpos hδ'pos).ne'
    · have hqreal : (1 : ℝ) < (Nat.card k : ℝ) := Nat.one_lt_cast.mpr (Finite.one_lt_card (α := k))
      have hpowgt : (1 : ℝ) < (Nat.card k : ℝ) ^ (δ * δ') :=
        one_lt_pow₀ hqreal (Nat.mul_pos hδpos hδ'pos).ne'
      intro h0
      have hre := congrArg Complex.re h0
      have hqre : ((1 : ℂ) - q ^ (δ * δ')).re = 1 - (Nat.card k : ℝ) ^ (δ * δ') := by
        dsimp only [q]
        rw [← Nat.cast_pow, Complex.sub_re, Complex.one_re, Complex.natCast_re, Nat.cast_pow]
      rw [hqre, Complex.zero_re] at hre
      linarith
    · rw [Finset.prod_ne_zero_iff]
      intro j _
      have heval_arg : Polynomial.eval (1 : ℂ) (Polynomial.C ω ^ (j : ℕ) * Polynomial.X) =
          ω ^ (j : ℕ) := by
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      rw [heval_arg]
      have hpow1 : (ω ^ (j : ℕ)) ^ δ = 1 := by
        rw [← pow_mul, mul_comm (j : ℕ), pow_mul, hω.pow_eq_one, one_pow]
      dsimp only [P]
      rw [eval_rawNumeratorPoly_of_pow_eq_one hF hpow1]
      have hhne : (Divisor.classNumber hF : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Divisor.classNumber_pos hF).ne'
      have hqreal : (1 : ℝ) < (Nat.card k : ℝ) := Nat.one_lt_cast.mpr (Finite.one_lt_card (α := k))
      have hnum : (Nat.card k : ℂ) ^ δ - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have : ((Nat.card k : ℂ) ^ δ - 1).re = (Nat.card k : ℝ) ^ δ - 1 := by
          rw [← Nat.cast_pow, Complex.sub_re, Complex.natCast_re, Complex.one_re, Nat.cast_pow]
        rw [this, Complex.zero_re] at hre
        linarith [one_lt_pow₀ hqreal hδpos.ne']
      have hden : (Nat.card k : ℂ) - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      exact mul_ne_zero hhne (div_ne_zero hnum hden)
  exact hRHS_ne heval1.symm

/-- The $L$-polynomial $L_F(t) \in \mathbb{Q}[t]$ of a function field $F / k$ over a finite
exact constant field $k$. -/
noncomputable def lPoly (hF : IsFunctionField k F) : ℚ[X] :=
  rawNumeratorPoly hF

theorem lPoly_toPowerSeries [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    Polynomial.coeToPowerSeries.ringHom (lPoly hF) =
      (1 - (PowerSeries.X : PowerSeries ℚ)) *
        (1 - PowerSeries.C (Nat.card k : ℚ) * (PowerSeries.X : PowerSeries ℚ)) *
        formalZetaSeries hF := by
  have h := rawNumeratorPoly_toPowerSeries hF hex
  rw [minPosDegree_eq_one hF hex, pow_one, pow_one] at h
  exact h

theorem lPoly_coeff_zero [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : (lPoly hF).coeff 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (lPoly_toPowerSeries hF hex)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_sub, map_sub, map_one,
    map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]
  simp only [mul_zero, sub_zero, one_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalZetaSeries, effectiveDivisorCount_zero,
    Nat.cast_one]

theorem lPoly_coeff_one [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    (lPoly hF).coeff 1 = (rationalPlaceCard hF : ℚ) - ((Nat.card k : ℚ) + 1) := by
  set q : ℚ := (Nat.card k : ℚ)
  have h := congrArg (PowerSeries.coeff 1) (lPoly_toPowerSeries hF hex)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h
  have hprod : (1 - (PowerSeries.X : PowerSeries ℚ)) *
      (1 - PowerSeries.C q * (PowerSeries.X : PowerSeries ℚ)) =
      1 - PowerSeries.C (q + 1) * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    rw [map_add, map_one]
    ring
  rw [hprod] at h
  rw [h, add_mul, sub_mul, one_mul, map_add, map_sub, coeff_formalZetaSeries,
    effectiveDivisorCount_one]
  have h1 : (PowerSeries.C (q + 1) * PowerSeries.X * formalZetaSeries hF).coeff 1 = q + 1 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0, coeff_formalZetaSeries,
      effectiveDivisorCount_zero, Nat.cast_one, mul_one]
  have h2 : (PowerSeries.C q * PowerSeries.X ^ 2 * formalZetaSeries hF).coeff 1 = 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp
  rw [h1, h2, add_zero]

theorem lPoly_natDegree_le [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : (lPoly hF).natDegree ≤ 2 * genus k F := by
  have hδ : minPosDegree hF = 1 := minPosDegree_eq_one hF hex
  dsimp only [lPoly, rawNumeratorPoly]
  rw [hδ, pow_one, pow_one]
  set q : ℚ := (Nat.card k : ℚ)
  set h : ℚ := (Divisor.classNumber hF : ℚ)
  set g : ℕ := genus k F
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · simp only [hg0, mul_zero, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_zero, zpow_one]
    have hconst : Polynomial.C (h / (q - 1)) *
        (Polynomial.C q * (1 - Polynomial.X) - (1 - Polynomial.C q * Polynomial.X)) =
        Polynomial.C h := by
      have hqsub : q - 1 ≠ 0 := by
        have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr (Finite.one_lt_card (α := k))
        linarith
      calc Polynomial.C (h / (q - 1)) *
              (Polynomial.C q * (1 - Polynomial.X) - (1 - Polynomial.C q * Polynomial.X))
          = Polynomial.C (h / (q - 1)) * Polynomial.C (q - 1) := by
              rw [map_sub, map_one]; ring
        _ = Polynomial.C (h / (q - 1) * (q - 1)) := (map_mul _ _ _).symm
        _ = Polynomial.C h := by rw [div_mul_cancel₀ _ hqsub]
    rw [hconst, Polynomial.natDegree_C]
  · have h1 : (1 - (Polynomial.X : ℚ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) Polynomial.natDegree_X_le)
    have h2 : (1 - Polynomial.C q * (Polynomial.X : ℚ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have hU : (∑ n ∈ Finset.range (2 * g - 1),
          Polynomial.C ((effectiveDivisorCount hF n : ℚ) -
            if 1 ∣ n then h * (q ^ ((n : ℤ) + 1 - g) - 1) / (q - 1) else 0) *
            Polynomial.X ^ n).natDegree ≤ 2 * g - 2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
        have hlt : n < 2 * g - 1 := Finset.mem_range.mp hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le n).trans (by omega))
      calc _ ≤ ((1 - (Polynomial.X : ℚ[X])) * (1 - Polynomial.C q * Polynomial.X)).natDegree +
            (∑ n ∈ Finset.range (2 * g - 1),
              Polynomial.C ((effectiveDivisorCount hF n : ℚ) -
                if 1 ∣ n then h * (q ^ ((n : ℤ) + 1 - g) - 1) / (q - 1) else 0) *
                Polynomial.X ^ n).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((1 - (Polynomial.X : ℚ[X])).natDegree +
              (1 - Polynomial.C q * (Polynomial.X : ℚ[X])).natDegree) + (2 * g - 2) :=
            Nat.add_le_add Polynomial.natDegree_mul_le hU
        _ ≤ (1 + 1) + (2 * g - 2) := Nat.add_le_add (Nat.add_le_add h1 h2) le_rfl
        _ = 2 * g := by omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ h2)).trans (by omega)
      exact (Polynomial.natDegree_C_mul_le _ _).trans h1

/-- Reciprocal-root factorization of a complex polynomial with constant term $1$. -/
private lemma exists_prod_one_sub_C_mul_X (p : ℂ[X]) (hp0 : p.coeff 0 = 1) :
    ∃ α : Fin p.natDegree → ℂ,
      p = ∏ i : Fin p.natDegree, (1 - Polynomial.C (α i) * Polynomial.X) := by
  have hpne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
  have hsplits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hsplits
  have hprod_roots := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (p := Polynomial.C p.leadingCoeff⁻¹ * p) ?_ ?_
  · have hscale : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have hroots_eq : (Polynomial.C p.leadingCoeff⁻¹ * p).roots = p.roots :=
        Polynomial.roots_C_mul p (inv_ne_zero hl)
      rw [hroots_eq] at hprod_roots
      calc p = Polynomial.C p.leadingCoeff * (Polynomial.C p.leadingCoeff⁻¹ * p) := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hl, map_one, one_mul]
        _ = Polynomial.C p.leadingCoeff *
              (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by rw [hprod_roots]
    have hno0 : ∀ r ∈ p.roots, r ≠ 0 := by
      intro r hr rfl
      have h0 : p.eval 0 = 0 := (Polynomial.mem_roots hpne).mp hr
      rw [← Polynomial.coeff_zero_eq_eval_zero, hp0] at h0
      exact one_ne_zero h0
    have heval0 : 1 = p.leadingCoeff * (p.roots.map fun r ↦ -r).prod := by
      have h0 := congrArg (Polynomial.eval 0) hscale
      rw [← Polynomial.coeff_zero_eq_eval_zero, hp0, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map] at h0
      simpa [Function.comp_def] using h0
    have hinv_prod : (p.roots.map fun r ↦ (-r)⁻¹).prod = p.leadingCoeff := by
      have hprod_ne : (p.roots.map fun r ↦ -r).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        simp only [Multiset.mem_map]
        rintro ⟨r, hr, h0⟩
        exact neg_ne_zero.mpr (hno0 r hr) h0
      have hmul1_aux : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
          (s.map fun r ↦ (-r)⁻¹).prod * (s.map fun r ↦ -r).prod = 1 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | @cons a s ih =>
          intro hs
          have ha0 : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
          have hih := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
          simp only [Multiset.map_cons, Multiset.prod_cons]
          calc (-a)⁻¹ * (s.map fun r ↦ (-r)⁻¹).prod * (-a * (s.map fun r ↦ -r).prod)
              = ((-a)⁻¹ * -a) * ((s.map fun r ↦ (-r)⁻¹).prod * (s.map fun r ↦ -r).prod) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ (neg_ne_zero.mpr ha0), hih, mul_one]
      have hmul1 := hmul1_aux p.roots hno0
      have h2 : p.leadingCoeff * (p.roots.map fun r ↦ -r).prod =
          (p.roots.map fun r ↦ (-r)⁻¹).prod * (p.roots.map fun r ↦ -r).prod := by
        rw [← heval0, hmul1]
      exact (mul_right_cancel₀ hprod_ne h2).symm
    have hfactor_aux : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
        Polynomial.C (s.map fun r ↦ (-r)⁻¹).prod *
          (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod =
        (s.map fun r ↦ 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a s ih =>
        intro hs
        have ha0 : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
        have hih := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
        calc Polynomial.C (-a)⁻¹ * Polynomial.C (s.map fun r ↦ (-r)⁻¹).prod *
              ((Polynomial.X - Polynomial.C a) *
                (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod)
            = (Polynomial.C (-a)⁻¹ * (Polynomial.X - Polynomial.C a)) *
                (Polynomial.C (s.map fun r ↦ (-r)⁻¹).prod *
                  (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod) := by ring
          _ = (1 - Polynomial.C a⁻¹ * Polynomial.X) *
                (s.map fun r ↦ 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
              rw [hih]
              congr 1
              rw [mul_sub, ← map_mul, inv_neg, neg_mul, inv_mul_cancel₀ ha0, map_neg, map_neg,
                map_one]
              ring
    have hfactor_ms : p = (p.roots.map fun r ↦ 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      conv_lhs => rw [hscale, ← hinv_prod]
      exact hfactor_aux p.roots hno0
    let L : List ℂ := p.roots.toList
    have hLlen : L.length = p.natDegree := by rw [Multiset.length_toList, hcard]
    refine ⟨fun i ↦ (L[i.val]'(by omega))⁻¹, ?_⟩
    conv_lhs => rw [hfactor_ms, ← Multiset.coe_toList p.roots]
    change (L.map fun r ↦ 1 - Polynomial.C r⁻¹ * Polynomial.X).prod = _
    rw [← Fin.prod_univ_getElem (L.map fun r ↦ 1 - Polynomial.C r⁻¹ * Polynomial.X)]
    refine Fintype.prod_equiv (finCongr (by rw [List.length_map, hLlen])) _ _ fun i ↦ ?_
    simp [L]
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hl]
  · rw [Polynomial.roots_C_mul p (inv_ne_zero hl),
      Polynomial.natDegree_C_mul (inv_ne_zero hl), hcard]

private lemma coeff_prod_one_sub_C_mul_X_pow {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {r : ℕ} (hr : 0 < r) :
    (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X ^ r)).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X ^ r)).coeff r = - ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one, hr.ne']
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    set P := ∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X ^ r)
    have hmul : (1 - Polynomial.C (a x) * Polynomial.X ^ r) * P =
        P - Polynomial.C (a x) * (Polynomial.X ^ r * P) := by ring
    rw [hmul]
    constructor
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hr, ih.1]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp [ih.1, ih.2]
      ring

private lemma prod_one_sub_C_mul_X_eq {r : ℕ} (hr : 0 < r) (c : ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    ∏ j : Fin r, (1 - Polynomial.C (c * ω ^ (j : ℕ)) * Polynomial.X) =
      1 - Polynomial.C (c ^ r) * Polynomial.X ^ r := by
  intro ω
  have h1 := prod_one_sub_mul_pow_poly hr Nat.one_pos
  simp only [pow_one, Nat.gcd_one_left, Nat.div_one, mul_one] at h1
  have h2 := congrArg (fun p : ℂ[X] ↦ p.comp (Polynomial.C c * Polynomial.X)) h1
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp] at h2
  have hL : ∏ j : Fin r, (1 - Polynomial.C (ω ^ (j : ℕ)) * (Polynomial.C c * Polynomial.X)) =
      ∏ j : Fin r, (1 - Polynomial.C (c * ω ^ (j : ℕ)) * Polynomial.X) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [← mul_assoc, ← map_mul, mul_comm c]
  have hR : 1 - (Polynomial.C c * Polynomial.X) ^ r =
      1 - Polynomial.C (c ^ r) * Polynomial.X ^ r := by
    rw [mul_pow, ← map_pow]
  rw [← hL, ← hR]
  exact h2

/-- Base-change formula for $N(F \cdot k_r)$ in terms of the reciprocal roots of $L_F$. -/
theorem exists_weilRoots_rationalPlaceCount [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ (d : ℕ) (α : Fin d → ℂ), d ≤ 2 * genus k F ∧
      ((rationalPlaceCard hF : ℂ) - ((Nat.card k : ℂ) + 1) = - ∑ i : Fin d, α i) ∧
      ∀ (r : ℕ) (_hr : 0 < r)
        (k' : Type*) (F' : Type*) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
        [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
        [FiniteDimensional k k'] [FiniteDimensional F F'],
        Module.finrank k k' = r → (hcomp : constantCompositum F k' F' = ⊤) →
        (rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℂ) -
            ((Nat.card k : ℂ) ^ r + 1) = - ∑ i : Fin d, (α i) ^ r := by
  set L : ℂ[X] := (lPoly hF).map (algebraMap ℚ ℂ)
  have hL0 : L.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, lPoly_coeff_zero hF hex, map_one]
  obtain ⟨α, hα⟩ := exists_prod_one_sub_C_mul_X L hL0
  have hd_le : L.natDegree ≤ 2 * genus k F :=
    Polynomial.natDegree_map_le.trans (lPoly_natDegree_le hF hex)
  refine ⟨L.natDegree, α, hd_le, ?_, ?_⟩
  · have h1 := (coeff_prod_one_sub_C_mul_X_pow (Finset.univ : Finset (Fin L.natDegree)) α
      Nat.one_pos).2
    simp only [pow_one] at h1
    rw [← hα, Polynomial.coeff_map, lPoly_coeff_one hF hex] at h1
    simpa only [map_sub, map_add, map_one, map_natCast] using h1
  · intro r hr k' F' _ _ _ _ _ _ _ _ _ _ hrank hcomp
    have _ : Finite k' := Module.finite_of_finite k
    have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
    have hex' : IsIntegrallyClosedIn k' F' := hex.of_constantCompositum_eq_top hcomp
    have hcardk' : Nat.card k' = Nat.card k ^ r := by
      rw [Module.natCard_eq_pow_finrank (K := k), hrank]
    set q : ℂ := (Nat.card k : ℂ)
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    set L' : ℂ[X] := (lPoly hF').map (algebraMap ℚ ℂ)
    set Z : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF)
    set Z' : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF')
    have hL_ps : Polynomial.coeToPowerSeries.ringHom L =
        (1 - (PowerSeries.X : PowerSeries ℂ)) *
          (1 - PowerSeries.C q * (PowerSeries.X : PowerSeries ℂ)) * Z := by
      have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (lPoly_toPowerSeries hF hex)
      rw [← coeToPowerSeries_map] at h1
      simpa only [L, Z, q, map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C,
        map_natCast] using h1
    have hL'_ps : Polynomial.coeToPowerSeries.ringHom L' =
        (1 - (PowerSeries.X : PowerSeries ℂ)) *
          (1 - PowerSeries.C (q ^ r) * (PowerSeries.X : PowerSeries ℂ)) * Z' := by
      have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) (lPoly_toPowerSeries hF' hex')
      rw [← coeToPowerSeries_map] at h1
      have hq' : algebraMap ℚ ℂ (Nat.card k' : ℚ) = q ^ r := by
        rw [map_natCast, hcardk', Nat.cast_pow]
      rw [map_mul, map_mul, map_sub, map_sub, map_one, map_mul,
        PowerSeries.map_X, PowerSeries.map_C, hq'] at h1
      exact h1
    have hexp_eq : PowerSeries.expand r hr.ne' Z' =
        ∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ)) Z := by
      have h := expand_zetaSeries_eq_prod_rescale hF hex hcomp
      have hprod : ∏ j : Fin (Module.finrank k k'), PowerSeries.rescale
          (Complex.exp (2 * Real.pi * Complex.I / (Module.finrank k k' : ℕ)) ^ (j : ℕ)) Z =
          ∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ)) Z := by
        refine Fintype.prod_equiv (finCongr hrank) _ _ fun j ↦ ?_
        simp [ω, hrank]
      rw [← hprod]
      simpa only [hrank, Z, Z'] using h
    have hL'_comp : L'.comp (Polynomial.X ^ r) =
        ∏ j : Fin r, L.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) := by
      apply Polynomial.coe_injective
      change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
      rw [← expand_coeToPowerSeries hr.ne', hL'_ps, map_prod]
      simp_rw [← rescale_coeToPowerSeries, hL_ps]
      simp only [map_mul, map_sub, map_one, PowerSeries.expand_X, PowerSeries.expand_C,
        PowerSeries.rescale_X, rescale_C, Finset.prod_mul_distrib, hexp_eq]
      have hfac1 : ∏ j : Fin r,
          (1 - PowerSeries.C (ω ^ (j : ℕ)) * (PowerSeries.X : PowerSeries ℂ)) =
          1 - (PowerSeries.X : PowerSeries ℂ) ^ r := by
        have hp := prod_one_sub_C_mul_X_eq hr 1
        simp only [one_mul, one_pow, map_one] at hp
        have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hp
        simpa only [map_prod, map_sub, map_one, map_mul, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hps
      have hfac2 : ∏ j : Fin r,
          (1 - PowerSeries.C q * (PowerSeries.C (ω ^ (j : ℕ)) * (PowerSeries.X : PowerSeries ℂ))) =
          1 - PowerSeries.C (q ^ r) * (PowerSeries.X : PowerSeries ℂ) ^ r := by
        have hp := prod_one_sub_C_mul_X_eq hr q
        have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hp
        simp only [map_prod, map_sub, map_one, map_mul, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hps
        rw [map_pow (PowerSeries.C : ℂ →+* PowerSeries ℂ) q r, ← hps]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_pow, mul_assoc]
      rw [hfac1, hfac2]
    have hprod_roots : ∏ j : Fin r, L.comp (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) =
        ∏ i : Fin L.natDegree, (1 - Polynomial.C ((α i) ^ r) * Polynomial.X ^ r) := by
      conv_lhs => rw [hα]
      simp_rw [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have := prod_one_sub_C_mul_X_eq hr (α i)
      simpa only [← mul_assoc, ← map_mul] using this
    rw [hprod_roots] at hL'_comp
    have hcoeff_r := congrArg (fun p : ℂ[X] ↦ p.coeff r) hL'_comp
    rw [(coeff_prod_one_sub_C_mul_X_pow (Finset.univ : Finset (Fin L.natDegree))
      (fun i ↦ (α i) ^ r) hr).2] at hcoeff_r
    have hLHS_coeff : (L'.comp (Polynomial.X ^ r)).coeff r = L'.coeff 1 := by
      have hexp := congrArg (PowerSeries.coeff r) (expand_coeToPowerSeries hr.ne' L')
      rw [PowerSeries.coeff_expand, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        Polynomial.coeff_coe] at hexp
      simp only [dvd_refl, ↓reduceIte, Nat.div_self hr] at hexp
      exact hexp.symm
    rw [hLHS_coeff, Polynomial.coeff_map, lPoly_coeff_one hF' hex'] at hcoeff_r
    have hq' : (Nat.card k' : ℂ) = q ^ r := by rw [hcardk', Nat.cast_pow]
    simpa only [map_sub, map_add, map_one, map_natCast, hq'] using hcoeff_r

end LPoly

/-! ### 3. Elementary power-sum criterion and Hasse--Weil reduction -/

section PowerSumBound

/-- Elementary finite-geometric-sum power-sum criterion: if $\left\|\sum_i \beta_i^m\right\| \le
C R^m$ for all sufficiently large $m$ (with $R > 0$), then $\|\beta_i\| \le R$ for every $i$. -/
theorem norm_le_of_powerSum_bound {n : ℕ} (β : Fin n → ℂ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (m₀ : ℕ) (hbound : ∀ m : ℕ, m₀ ≤ m → ‖∑ i : Fin n, (β i) ^ m‖ ≤ C * R ^ m) :
    ∀ i : Fin n, ‖β i‖ ≤ R := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i; exact i.elim0
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ ‖β i‖) hne
  set M : ℝ := ‖β i₀‖
  have hRM : R < M := hi₁.trans_le (hi₀max i₁ (Finset.mem_univ _))
  have hMpos : 0 < M := hR.trans hRM
  have hβ₀ne : β i₀ ≠ 0 := norm_pos_iff.mp hMpos
  set S_eq : Finset (Fin n) := Finset.univ.filter fun i ↦ β i = β i₀
  set S_ne : Finset (Fin n) := Finset.univ.filter fun i ↦ β i ≠ β i₀
  have hSeq_pos : 1 ≤ S_eq.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  -- Minimum distance of `β i / β i₀` from `1` over `i ∈ S_ne`.
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S_ne, δ ≤ ‖(1 : ℂ) - β i / β i₀‖ := by
    by_cases hSne : S_ne.Nonempty
    · obtain ⟨j₀, hj₀, hj₀min⟩ := Finset.exists_min_image S_ne
        (fun i ↦ ‖(1 : ℂ) - β i / β i₀‖) hSne
      refine ⟨‖(1 : ℂ) - β j₀ / β i₀‖, ?_, hj₀min⟩
      rw [norm_pos_iff, sub_ne_zero]
      intro h1
      have hne0 := (Finset.mem_filter.mp hj₀).2
      exact hne0 ((div_eq_one_iff_eq hβ₀ne).mp h1.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hSne] at hi⟩
  -- Uniform bound on partial sums `∑_{m=1}^{N-1} (∑_i β_i^m) * t^m` for `‖t‖ = r / M`.
  set B_init : ℝ := ∑ m ∈ Finset.Ico 1 (max 1 m₀), ‖∑ i : Fin n, (β i) ^ m‖ / M ^ m
  have hBinit_nn : 0 ≤ B_init :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hMpos.le m)
  have hRMlt : R / M < 1 := (div_lt_one hMpos).mpr hRM
  have h1RMpos : 0 < 1 - R / M := by linarith
  set U : ℝ := B_init + C / (1 - R / M) + (n : ℝ) * (4 / δ) + 1
  have hUpos : 0 < U := by positivity
  set ε : ℝ := min (1 / 2) (min (δ / 2) (1 / (4 * U)))
  have hεpos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_U : ε ≤ 1 / (4 * U) := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := 1 - ε
  have hr_ge : 1 / 2 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hr_lt1
  set N : ℕ := max (max 1 m₀) (N₀ + 2)
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 m₀) (le_max_left _ _)
  have hNm₀ : max 1 m₀ ≤ N := le_max_left _ _
  have hrN_le : r ^ (N - 1) ≤ 1 / 2 := by
    have hge : N₀ ≤ N - 1 := by omega
    exact (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hge).trans hN₀.le
  set t : ℂ := (r : ℂ) / β i₀
  have ht_norm : ‖t‖ = r / M := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  set S_N : ℂ := ∑ m ∈ Finset.Ico 1 N, (∑ i : Fin n, (β i) ^ m) * t ^ m
  -- Upper bound on `‖S_N‖`.
  have hUpper : ‖S_N‖ ≤ B_init + C / (1 - R / M) := by
    have hsplit : Finset.Ico 1 N = Finset.Ico 1 (max 1 m₀) ∪ Finset.Ico (max 1 m₀) N :=
      (Finset.Ico_union_Ico_eq_Ico (le_max_left 1 m₀) hNm₀).symm
    have hdisj : Disjoint (Finset.Ico 1 (max 1 m₀)) (Finset.Ico (max 1 m₀) N) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (max 1 m₀) N
    dsimp only [S_N]
    rw [hsplit, Finset.sum_union hdisj]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_pow, ht_norm, div_pow, mul_div_assoc']
      have hrp : r ^ m ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
      calc ‖∑ i : Fin n, (β i) ^ m‖ * r ^ m / M ^ m
          ≤ ‖∑ i : Fin n, (β i) ^ m‖ * 1 / M ^ m := by gcongr
        _ = ‖∑ i : Fin n, (β i) ^ m‖ / M ^ m := by rw [mul_one]
    · refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ m ∈ Finset.Ico (max 1 m₀) N,
          ‖(∑ i : Fin n, (β i) ^ m) * t ^ m‖ ≤ C * (R / M) ^ m := fun m hm ↦ by
        have hm0 : m₀ ≤ m := le_trans (le_max_right 1 m₀) (Finset.mem_Ico.mp hm).1
        rw [norm_mul, norm_pow, ht_norm]
        have h1 := hbound m hm0
        have hrp : r ^ m ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
        calc ‖∑ i : Fin n, (β i) ^ m‖ * (r / M) ^ m
            ≤ (C * R ^ m) * (r / M) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C * (R / M) ^ m * r ^ m := by rw [div_pow, div_pow]; ring
          _ ≤ C * (R / M) ^ m * 1 :=
              mul_le_mul_of_nonneg_left hrp (mul_nonneg hC (by positivity))
          _ = C * (R / M) ^ m := mul_one _
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have hsub : Finset.Ico (max 1 m₀) N ⊆ Finset.range N := fun m hm ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      rw [geom_sum_eq hRMlt.ne]
      have hneg_eq : ((R / M) ^ N - 1) / (R / M - 1) = (1 - (R / M) ^ N) / (1 - R / M) := by
        have hRMne : R / M - 1 ≠ 0 := by linarith
        have h1RMne : 1 - R / M ≠ 0 := h1RMpos.ne'
        rw [div_eq_div_iff hRMne h1RMne]
        ring
      rw [hneg_eq, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg hR.le hMpos.le) N])
        h1RMpos.le
  -- Rewrite `S_N` by swapping sums and splitting `S_eq` vs `S_ne`.
  have hswap : S_N = ∑ i : Fin n, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m := by
    dsimp only [S_N]
    simp_rw [Finset.sum_mul, ← mul_pow]
    exact Finset.sum_comm
  have hpart : (Finset.univ : Finset (Fin n)) = S_eq ∪ S_ne := by
    ext i; simp [S_eq, S_ne, em]
  have hpart_disj : Disjoint S_eq S_ne := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  rw [hpart, Finset.sum_union hpart_disj] at hswap
  -- Evaluate the `S_eq` sum explicitly.
  have hgeom_ico : ∀ z : ℂ, z ≠ 1 →
      ∑ m ∈ Finset.Ico 1 N, z ^ m = z * (1 - z ^ (N - 1)) / (1 - z) := by
    intro z hz
    have hshift : ∑ m ∈ Finset.Ico 1 N, z ^ m = ∑ k ∈ Finset.range (N - 1), z ^ (k + 1) := by
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        have := Finset.mem_Ico.mp hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 := (Finset.mem_Ico.mp hm₁).1
        have h2 := (Finset.mem_Ico.mp hm₂).1
        omega
      · intro k hk
        refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by
          have := Finset.mem_range.mp hk; omega⟩, Nat.add_sub_cancel k 1⟩
      · intro m hm
        have h1 := (Finset.mem_Ico.mp hm).1
        rw [Nat.sub_add_cancel h1]
    rw [hshift]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hz]
    have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
    ring
  have hEq_val : ∑ i ∈ S_eq, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m =
      ((S_eq.card : ℝ) * (r * (1 - r ^ (N - 1)) / ε) : ℝ) := by
    have hterm : ∀ i ∈ S_eq, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m =
        ((r * (1 - r ^ (N - 1)) / ε : ℝ) : ℂ) := by
      intro i hi
      have hbi : β i = β i₀ := (Finset.mem_filter.mp hi).2
      have hprod : β i * t = (r : ℂ) := by
        rw [hbi]; dsimp only [t]; exact mul_div_cancel₀ _ hβ₀ne
      rw [hprod, hgeom_ico (r : ℂ) (by exact_mod_cast hr_lt1.ne)]
      push_cast
      have h1r : (1 : ℂ) - (r : ℂ) = (ε : ℂ) := by
        dsimp only [r]; push_cast; ring
      rw [h1r]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    push_cast
    rfl
  have hEq_norm : 1 / (4 * ε) ≤ ‖∑ i ∈ S_eq, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m‖ := by
    rw [hEq_val, Complex.norm_real, Real.norm_of_nonneg (by
      refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hr_pos.le ?_) hεpos.le)
      linarith [hrN_le])]
    have h1 : (1 : ℝ) ≤ (S_eq.card : ℝ) := by exact_mod_cast hSeq_pos
    have h2 : (1 / 2 : ℝ) ≤ 1 - r ^ (N - 1) := by linarith
    have h3 : (1 / 4 : ℝ) ≤ r * (1 - r ^ (N - 1)) := by nlinarith
    calc 1 / (4 * ε) = (1 / 4) / ε := by ring
      _ ≤ (r * (1 - r ^ (N - 1))) / ε := div_le_div_of_nonneg_right h3 hεpos.le
      _ = 1 * (r * (1 - r ^ (N - 1)) / ε) := (one_mul _).symm
      _ ≤ (S_eq.card : ℝ) * (r * (1 - r ^ (N - 1)) / ε) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  -- Bound the `S_ne` sum from above by `n * (4 / δ)`.
  have hNe_norm : ‖∑ i ∈ S_ne, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m‖ ≤ (n : ℝ) * (4 / δ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_ne : ∀ i ∈ S_ne, ‖∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m‖ ≤ 4 / δ := by
      intro i hi
      set u : ℂ := β i / β i₀
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one hMpos).mpr (hi₀max i (Finset.mem_univ _))
      have hbt : β i * t = (r : ℂ) * u := by
        dsimp only [t, u]; ring
      have hbt_norm : ‖β i * t‖ ≤ r := by
        rw [hbt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le hu_norm
      have hbt_ne1 : β i * t ≠ 1 := by
        intro h1
        have := congrArg norm h1
        rw [norm_one] at this
        linarith
      rw [hgeom_ico (β i * t) hbt_ne1, norm_div, norm_mul]
      have hden_ge : δ / 2 ≤ ‖(1 : ℂ) - β i * t‖ := by
        have hdecomp : (1 : ℂ) - β i * t = (1 - u) - (-(ε : ℂ) * u) := by
          rw [hbt]
          dsimp only [r]
          push_cast
          ring
        rw [hdecomp]
        have htri := norm_sub_norm_le ((1 : ℂ) - u) (-(ε : ℂ) * u)
        have hεu : ‖-(ε : ℂ) * u‖ ≤ ε := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
          exact mul_le_of_le_one_right hεpos.le hu_norm
        have h1u : δ ≤ ‖(1 : ℂ) - u‖ := hδle i hi
        linarith
      have hnum_le : ‖β i * t‖ * ‖(1 : ℂ) - (β i * t) ^ (N - 1)‖ ≤ 2 := by
        have h1 : ‖β i * t‖ ≤ 1 := hbt_norm.trans hr_lt1.le
        have h2 : ‖(1 : ℂ) - (β i * t) ^ (N - 1)‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_pow]
          linarith [pow_le_one₀ (norm_nonneg (β i * t)) h1 (n := N - 1)]
        nlinarith [norm_nonneg (β i * t)]
      calc ‖β i * t‖ * ‖(1 : ℂ) - (β i * t) ^ (N - 1)‖ / ‖(1 : ℂ) - β i * t‖
          ≤ 2 / (δ / 2) := div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
        _ = 4 / δ := by ring
    refine (Finset.sum_le_sum hterm_ne).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S_ne.card : ℝ) ≤ (n : ℝ) := by
      have : S_ne.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  -- Combine lower and upper bounds on `‖S_N‖` for contradiction.
  have hLower : 1 / (4 * ε) - (n : ℝ) * (4 / δ) ≤ ‖S_N‖ := by
    rw [hswap]
    have htri := norm_sub_norm_le
      (∑ i ∈ S_eq, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m)
      (- ∑ i ∈ S_ne, ∑ m ∈ Finset.Ico 1 N, (β i * t) ^ m)
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hbig : U ≤ 1 / (4 * ε) := by
    have h4ε : 4 * ε ≤ 1 / U := by
      have := mul_le_mul_of_nonneg_left hε_U (show (0 : ℝ) ≤ 4 by norm_num)
      calc 4 * ε ≤ 4 * (1 / (4 * U)) := this
        _ = 1 / U := by field_simp
    refine (le_div_iff₀ (show (0 : ℝ) < 4 * ε by positivity)).mpr ?_
    calc U * (4 * ε) ≤ U * (1 / U) := mul_le_mul_of_nonneg_left h4ε hUpos.le
      _ = 1 := mul_one_div_cancel hUpos.ne'
  dsimp only [U] at hbig
  linarith

/-- **Hasse--Weil reduction**: if along some arithmetic progression $s m$ ($s > 0$, $m \ge m_0$)
every degree-$(s m)$ constant field extension $F' = F \cdot k'$ satisfies a two-sided asymptotic
estimate $|N(F') - (q^{s m} + 1)| \le C (\sqrt{q})^{s m}$, then $F / k$ satisfies the sharp
Hasse--Weil bound $|N(F) - (q + 1)| \le 2 g \sqrt{q}$. -/
theorem abs_rationalPlaceCount_sub_le_of_asymptotic {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {s m₀ : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C)
    (hasymp : ∀ m : ℕ, m₀ ≤ m →
      ∀ (k' : Type v) (F' : Type v) [Field k'] [Field F'] [Algebra k k'] [Algebra k F']
        [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
        [FiniteDimensional k k'] [FiniteDimensional F F'],
        Module.finrank k k' = s * m → (hcomp : constantCompositum F k' F' = ⊤) →
        |(rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
            ((Nat.card k : ℝ) ^ (s * m) + 1)| ≤
          C * (Real.sqrt (Nat.card k)) ^ (s * m)) :
    |(rationalPlaceCard hF : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  obtain ⟨d, α, hd_le, hsum1, hsum_ext⟩ := exists_weilRoots_rationalPlaceCount hF hex
  set q : ℝ := (Nat.card k : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr (Nat.card_pos (α := k))
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hβ_bound : ∀ m : ℕ, max 1 m₀ ≤ m →
      ‖∑ i : Fin d, ((α i) ^ s) ^ m‖ ≤ C * ((Real.sqrt q) ^ s) ^ m := by
    intro m hm
    have hm₀ : m₀ ≤ m := le_trans (le_max_right 1 m₀) hm
    have hsm : 0 < s * m := Nat.mul_pos hs (le_trans (le_max_left 1 m₀) hm)
    obtain ⟨F', k', hfin, _, _, hrank, _, hcomp⟩ :=
      exists_constantExtension_finrank_eq (k := k) F (s * m) hsm
    have _ : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
    have hest := hasymp m hm₀ k' F' hrank hcomp
    have hform := hsum_ext (s * m) hsm k' F' hrank hcomp
    have hpow : ∑ i : Fin d, ((α i) ^ s) ^ m = ∑ i : Fin d, (α i) ^ (s * m) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]
    rw [hpow, ← norm_neg, ← hform]
    have hcast : ((rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℂ) -
        ((Nat.card k : ℂ) ^ (s * m) + 1)) =
        (((rationalPlaceCard (hF.of_constantCompositum_eq_top hcomp) : ℝ) -
          (q ^ (s * m) + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
    exact hest
  have hα_s : ∀ i : Fin d, ‖(α i) ^ s‖ ≤ (Real.sqrt q) ^ s :=
    norm_le_of_powerSum_bound (fun i ↦ (α i) ^ s) (pow_pos hsqrt_pos s) hC (max 1 m₀) hβ_bound
  have hα_le : ∀ i : Fin d, ‖α i‖ ≤ Real.sqrt q := fun i ↦ by
    have h1 := hα_s i
    rw [norm_pow] at h1
    by_contra hlt
    push Not at hlt
    have hgt := pow_lt_pow_left₀ hlt hsqrt_pos.le hs.ne'
    linarith
  have hcast1 : ((rationalPlaceCard hF : ℂ) - ((Nat.card k : ℂ) + 1)) =
      (((rationalPlaceCard hF : ℝ) - (q + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  have hnorm1 : |(rationalPlaceCard hF : ℝ) - (q + 1)| = ‖∑ i : Fin d, α i‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hcast1, hsum1, norm_neg]
  rw [hnorm1]
  calc ‖∑ i : Fin d, α i‖
      ≤ ∑ i : Fin d, ‖α i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, Real.sqrt q := Finset.sum_le_sum fun i _ ↦ hα_le i
    _ = (d : ℝ) * Real.sqrt q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ ≤ (2 * (genus k F : ℝ)) * Real.sqrt q := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg q)
        exact_mod_cast hd_le

end PowerSumBound

end TauCeti
