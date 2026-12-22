module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.CompleteIntersection
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.NoetherNormalization
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.MvPolynomial.Homogenization
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Ideal Homogenization, Point Counting, and Homogeneous Jet Interpolation

This module builds the homogenization, finite-field point-counting, degree-filtration, and
jet-interpolation infrastructure used in Poonen's Bertini theorem over finite fields
(`FiniteBertini.lean`):

1. **Homogenization properties** (`isPrime_homogIdeal`, `ringKrullDim_quotient_homogIdeal_ge`,
   `eq_of_homogIdeal_le_homogIdeal_of_isMaximal`): primality, Krull dimension bound, and
   incomparability for closed points over `Ideal.homogenization`.
2. **Effective point counting** (`card_algHom_le_of_ringKrullDim_le`, `card_maxIdeal_finrank_le`):
   via Noether normalization and `card_algHom_le_finrank`, bounding the number of closed points of
   degree `e` on a `d`-dimensional finite-type `k`-scheme by `N * q^{d e}` with `N` independent of
   `e`.
3. **Degree filtration and jet interpolation** (`finrank_filtration_ge_of_not_finite`,
   `finrank_filtration_ge_of_finite`, `exists_homogeneous_notMem_finset`,
   `exists_homogeneous_jet_interpolation`): lower bounds on images of bounded-degree polynomials,
   homogeneous prime avoidance over arbitrary fields, and simultaneous nonvanishing / tangent-jet
   interpolation for homogeneous polynomials in a given ideal.
-/

public section

open MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Parahoric

universe u v

/-! ### 1. Homogenization of Ideals -/

section HomogIdeal

variable {k : Type u} [Field k]

private theorem homogeneousComponent_mul_eq_sum {σ : Type*} (d : ℕ)
    (F G : MvPolynomial σ k) :
    homogeneousComponent d (F * G) =
      ∑ a ∈ Finset.range (d + 1),
        homogeneousComponent a F * homogeneousComponent (d - a) G := by
  have hF : F = ∑ a ∈ Finset.range (F.totalDegree + d + 1), homogeneousComponent a F := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn => ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  have hG : G = ∑ b ∈ Finset.range (G.totalDegree + d + 1), homogeneousComponent b G := by
    conv_lhs => rw [← sum_homogeneousComponent G]
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
      (by simp only [Finset.mem_range] at hn; omega)) fun n _ hn => ?_
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range, not_lt] at hn; omega)
  conv_lhs => rw [hF, hG, Finset.sum_mul]
  rw [map_sum]
  trans ∑ a ∈ Finset.range (F.totalDegree + d + 1),
      if a ≤ d then homogeneousComponent a F * homogeneousComponent (d - a) G else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, map_sum]
    by_cases had : a ≤ d
    · simp only [had, ↓reduceIte]
      rw [Finset.sum_eq_single (d - a)]
      · have hhom :
            (homogeneousComponent a F * homogeneousComponent (d - a) G).IsHomogeneous d := by
          have := (homogeneousComponent_isHomogeneous a F).mul
            (homogeneousComponent_isHomogeneous (d - a) G)
          rwa [Nat.add_sub_of_le had] at this
        exact homogeneousComponent_eq_self hhom
      · intro b _ hne
        have hhom := (homogeneousComponent_isHomogeneous a F).mul
          (homogeneousComponent_isHomogeneous b G)
        rw [homogeneousComponent_of_mem hhom]
        have hne' : d ≠ a + b := by omega
        simp [hne']
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · simp only [had, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hhom := (homogeneousComponent_isHomogeneous a F).mul
        (homogeneousComponent_isHomogeneous b G)
      rw [homogeneousComponent_of_mem hhom]
      have hne' : d ≠ a + b := by omega
      simp [hne']
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

theorem X_notMem_homogIdeal {M : ℕ} (i : Fin (M + 1)) {I : Ideal (MvPolynomial (Fin M) k)}
    (hI : I ≠ ⊤) :
    X i ∉ (Ideal.homogenization I i).toIdeal := by
  rw [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff_of_isHomogeneous (isHomogeneous_X k i)]
  simpa using mt (Ideal.eq_top_iff_one I).mpr hI

theorem homogIdeal_mono {M : ℕ} (i : Fin (M + 1)) {I J : Ideal (MvPolynomial (Fin M) k)}
    (h : I ≤ J) :
    (Ideal.homogenization I i).toIdeal ≤ (Ideal.homogenization J i).toIdeal :=
  fun _ hF => Ideal.mem_homogenization_iff.mpr fun d =>
    h (Ideal.mem_homogenization_iff.mp hF d)

theorem homogIdeal_injective {M : ℕ} (i : Fin (M + 1)) :
    Function.Injective
      (fun I : Ideal (MvPolynomial (Fin M) k) => (Ideal.homogenization I i).toIdeal) := by
  intro I J h
  have := congrArg (Ideal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) h
  simpa only [Ideal.map_dehomogenize_homogenization] using this

theorem isPrime_homogIdeal {M : ℕ} (i : Fin (M + 1)) (P : Ideal (MvPolynomial (Fin M) k))
    [hP : P.IsPrime] : (Ideal.homogenization P i).toIdeal.IsPrime := by
  classical
  refine ⟨fun htop => ?_, fun {F G} hFG => ?_⟩
  · exact X_notMem_homogIdeal i hP.ne_top (htop.symm ▸ Submodule.mem_top)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hF, hG⟩ := hnot
    rw [HomogeneousIdeal.mem_iff, Ideal.mem_homogenization_iff] at hF hG
    push Not at hF hG
    let a := Nat.find hF
    let b := Nat.find hG
    have ha : TauCeti.dehomogenize i (homogeneousComponent a F) ∉ P := Nat.find_spec hF
    have hb : TauCeti.dehomogenize i (homogeneousComponent b G) ∉ P := Nat.find_spec hG
    have ha_min : ∀ c < a, TauCeti.dehomogenize i (homogeneousComponent c F) ∈ P := fun c hc =>
      by_contra (Nat.find_min hF hc)
    have hb_min : ∀ e < b, TauCeti.dehomogenize i (homogeneousComponent e G) ∈ P := fun e he =>
      by_contra (Nat.find_min hG he)
    have hsum : TauCeti.dehomogenize i (homogeneousComponent (a + b) (F * G)) ∈ P :=
      Ideal.mem_homogenization_iff.mp hFG (a + b)
    rw [homogeneousComponent_mul_eq_sum, map_sum] at hsum
    have hrest : ∑ c ∈ (Finset.range (a + b + 1)).erase a,
        TauCeti.dehomogenize i
          (homogeneousComponent c F * homogeneousComponent (a + b - c) G) ∈ P := by
      refine P.sum_mem fun c hc => ?_
      rw [map_mul]
      have hne : c ≠ a := (Finset.mem_erase.mp hc).1
      have hc_lt : c < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
      by_cases hlt : c < a
      · exact P.mul_mem_right _ (ha_min c hlt)
      · exact P.mul_mem_left _ (hb_min (a + b - c) (by omega))
    have hmem_a : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_a, Nat.add_sub_cancel_left] at hsum
    have hprod : TauCeti.dehomogenize i (homogeneousComponent a F) *
        TauCeti.dehomogenize i (homogeneousComponent b G) ∈ P := by
      rw [← map_mul]
      simpa using P.sub_mem hsum hrest
    exact (hP.mem_or_mem hprod).elim ha hb

private theorem map_C_eq_ker_mapRingHom' {A : Type u} [CommRing A] (r : Ideal A) :
    r.map Polynomial.C = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk r)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro f hf
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
    rw [f.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have hcoeff := congrArg (fun p => p.coeff n) hf
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

/-- Homogenizing a prime ideal raises the Krull dimension of the quotient by at least `1`. -/
theorem ringKrullDim_quotient_homogIdeal_ge {M : ℕ} (i : Fin (M + 1))
    (P : Ideal (MvPolynomial (Fin M) k)) :
    ringKrullDim (MvPolynomial (Fin M) k ⧸ P) + 1 ≤
      ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ (Ideal.homogenization P i).toIdeal) := by
  let H := Ideal.homogenization P i
  let A := MvPolynomial (Fin M) k ⧸
    H.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))
  have hAe : A ≃+* MvPolynomial (Fin M) k ⧸ P :=
    (Ideal.quotientEquivAlgOfEq k Ideal.map_dehomogenize_homogenization).toRingEquiv
  rw [← ringKrullDim_eq_of_ringEquiv hAe]
  let S := MvPolynomial (Fin (M + 1)) k ⧸ H.toIdeal
  let L := Localization.Away (Polynomial.X : Polynomial A)
  have hL_le : ringKrullDim L ≤ ringKrullDim S := by
    rw [← ringKrullDim_eq_of_ringEquiv (coneAwayEquivLaurent H i).toRingEquiv]
    have hmono : Monotone
        (PrimeSpectrum.comap
          (algebraMap S (Localization.Away (Ideal.Quotient.mk H.toIdeal (X i))))) :=
      fun _ _ h => Ideal.comap_mono h
    exact Order.krullDim_le_of_strictMono _
      (hmono.strictMono_of_injective
        (PrimeSpectrum.localization_comap_injective
          (Localization.Away (Ideal.Quotient.mk H.toIdeal (X i)))
          (.powers (Ideal.Quotient.mk H.toIdeal (X i)))))
  refine le_trans ?_ hL_le
  change Order.krullDim (PrimeSpectrum A) + 1 ≤ Order.krullDim (PrimeSpectrum L)
  have hchain : ∀ l : LTSeries (PrimeSpectrum A),
      ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum L) := by
    intro l
    let q : Fin (l.length + 2) → Ideal (Polynomial A) := fun idx =>
      if h : idx.val < l.length + 1 then
        (l ⟨idx.val, h⟩).asIdeal.map Polynomial.C
      else
        RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A)))
    have hq_prime : ∀ idx, (q idx).IsPrime := fun idx => by
      dsimp only [q]
      split_ifs with h
      · have _ : (l ⟨idx.val, h⟩).asIdeal.IsPrime := (l ⟨idx.val, h⟩).isPrime
        rw [map_C_eq_ker_mapRingHom']
        exact RingHom.ker_isPrime _
      · have _ : l.last.asIdeal.IsPrime := l.last.isPrime
        exact RingHom.ker_isPrime _
    have hq_notX : ∀ idx, Polynomial.X ∉ q idx := fun idx => by
      dsimp only [q]
      split_ifs with h
      · rw [map_C_eq_ker_mapRingHom', RingHom.mem_ker, Polynomial.coe_mapRingHom,
          Polynomial.map_X]
        intro h0
        have hc := congrArg (fun p : Polynomial _ => p.coeff 1) h0
        simp only [Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
        exact (l ⟨idx.val, h⟩).isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
      · rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_X]
        intro h1
        exact l.last.isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1))
    have hq_strict : StrictMono q := by
      intro a b hab
      have hlt_a : a.val < l.length + 1 := by omega
      by_cases hlt_b : b.val < l.length + 1
      · dsimp only [q]
        simp only [hlt_a, hlt_b, ↓reduceDIte]
        have hlab : (l ⟨a.val, hlt_a⟩).asIdeal < (l ⟨b.val, hlt_b⟩).asIdeal :=
          l.strictMono (show (⟨a.val, hlt_a⟩ : Fin (l.length + 1)) < ⟨b.val, hlt_b⟩ from hab)
        refine lt_of_le_of_ne (Ideal.map_mono hlab.le) fun heq => hlab.ne ?_
        ext x
        have hx := congrArg (fun I : Ideal (Polynomial A) => Polynomial.C x ∈ I) heq
        simpa [map_C_eq_ker_mapRingHom', Polynomial.coe_mapRingHom,
          Ideal.Quotient.eq_zero_iff_mem] using hx
      · dsimp only [q]
        simp only [hlt_a, hlt_b, ↓reduceDIte]
        have hle_last : (l ⟨a.val, hlt_a⟩).asIdeal ≤ l.last.asIdeal := by
          by_cases hae : a.val = l.length
          · change (l ⟨a.val, hlt_a⟩).asIdeal ≤ (l (Fin.last l.length)).asIdeal
            have heq_fin : (⟨a.val, hlt_a⟩ : Fin (l.length + 1)) = Fin.last l.length :=
              Fin.ext hae
            rw [heq_fin]
          · exact (l.strictMono (show (⟨a.val, hlt_a⟩ : Fin (l.length + 1)) < Fin.last l.length by
              exact Fin.mk_lt_mk.mpr (by omega))).le
        have hle_map : (l ⟨a.val, hlt_a⟩).asIdeal.map Polynomial.C ≤
            RingHom.ker ((Ideal.Quotient.mk l.last.asIdeal).comp
              (Polynomial.evalRingHom (1 : A))) := by
          rw [Ideal.map_le_iff_le_comap]
          intro x hx
          rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem]
          exact hle_last hx
        refine lt_of_le_of_ne hle_map fun heq => ?_
        have hX1 : Polynomial.X - 1 ∈ RingHom.ker
            ((Ideal.Quotient.mk l.last.asIdeal).comp (Polynomial.evalRingHom (1 : A))) := by
          rw [RingHom.mem_ker, RingHom.comp_apply, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
        rw [← heq, map_C_eq_ker_mapRingHom', RingHom.mem_ker, Polynomial.coe_mapRingHom,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hX1
        have hc := congrArg (fun p : Polynomial _ => p.coeff 1) hX1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
        exact (l ⟨a.val, hlt_a⟩).isPrime.ne_top
          ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hc))
    let lL : LTSeries (PrimeSpectrum L) :=
      { length := l.length + 1
        toFun := fun idx =>
          ⟨(q idx).map (algebraMap (Polynomial A) L),
            IsLocalization.isPrime_of_isPrime_disjoint (.powers Polynomial.X) L (q idx)
              (hq_prime idx)
              ((Ideal.disjoint_powers_iff_notMem Polynomial.X (hq_prime idx).isRadical).mpr
                (hq_notX idx))⟩
        step := fun i => by
          have hlt : q i.castSucc < q i.succ := hq_strict i.castSucc_lt_succ
          have hle : (q i.castSucc).map (algebraMap (Polynomial A) L) ≤
              (q i.succ).map (algebraMap (Polynomial A) L) := Ideal.map_mono hlt.le
          refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
          have h1 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
            (hq_prime i.castSucc)
            ((Ideal.disjoint_powers_iff_notMem Polynomial.X
              (hq_prime i.castSucc).isRadical).mpr (hq_notX i.castSucc))
          have h2 := IsLocalization.under_map_of_isPrime_disjoint (.powers Polynomial.X) L
            (hq_prime i.succ)
            ((Ideal.disjoint_powers_iff_notMem Polynomial.X
              (hq_prime i.succ).isRadical).mpr (hq_notX i.succ))
          rw [← h1, ← h2, heq] }
    exact Order.LTSeries.length_le_krullDim lL
  rcases isEmpty_or_nonempty (LTSeries (PrimeSpectrum A)) with hE | ⟨⟨l₀⟩⟩
  · rw [Order.krullDim, iSup_of_empty]
    exact bot_le
  · cases hL : Order.krullDim (PrimeSpectrum L) with
    | bot =>
      have h0 := hchain l₀
      rw [hL] at h0
      exact absurd h0 (by simp)
    | coe v =>
      cases v with
      | top => exact le_top
      | coe n =>
        have hn : ∀ l : LTSeries (PrimeSpectrum A), l.length + 1 ≤ n := fun l => by
          have h := hchain l
          rw [hL] at h
          exact_mod_cast h
        have hpos : 1 ≤ n := by have := hn l₀; omega
        have hle : Order.krullDim (PrimeSpectrum A) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
          rw [Order.krullDim]
          refine iSup_le fun l => ?_
          have := hn l
          exact_mod_cast (show l.length ≤ n - 1 by omega)
        calc Order.krullDim (PrimeSpectrum A) + 1
            ≤ ((n - 1 : ℕ) : WithBot ℕ∞) + 1 := add_le_add hle le_rfl
          _ = ((n : ℕ) : WithBot ℕ∞) := by
              have : (n - 1) + 1 = n := Nat.sub_add_cancel hpos
              exact_mod_cast this

/-- **Zariski's lemma** via Mathlib's `finite_of_finite_type_of_isJacobsonRing`: the residue field
of any maximal ideal of a finite-type `k`-algebra is finite-dimensional over `k`. -/
theorem finite_quotient_of_isMaximal {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    Module.Finite k (A ⧸ m) := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have _ : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  exact finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)

/-- Homogenizations of maximal ideals (closed points of `ℙ^M_k`) are pairwise incomparable: an
inclusion forces equality. -/
theorem eq_of_homogIdeal_le_homogIdeal_of_isMaximal {M : ℕ} {r₁ r₂ : Fin (M + 1)}
    {m₁ m₂ : Ideal (MvPolynomial (Fin M) k)} [hm₁ : m₁.IsMaximal] [hm₂ : m₂.IsMaximal]
    (hle : (Ideal.homogenization m₁ r₁).toIdeal ≤ (Ideal.homogenization m₂ r₂).toIdeal) :
    (Ideal.homogenization m₁ r₁).toIdeal = (Ideal.homogenization m₂ r₂).toIdeal := by
  have _ : (Ideal.homogenization m₂ r₂).toIdeal.IsPrime := isPrime_homogIdeal r₂ m₂
  by_cases hx : X r₁ ∈ (Ideal.homogenization m₂ r₂).toIdeal
  · exfalso
    have _ : Module.Finite k (MvPolynomial (Fin M) k ⧸ m₁) := finite_quotient_of_isMaximal m₁
    have _ : Algebra.IsIntegral k (MvPolynomial (Fin M) k ⧸ m₁) :=
      Algebra.IsIntegral.of_finite k _
    have hall : ∀ l : Fin (M + 1), X l ∈ (Ideal.homogenization m₂ r₂).toIdeal := by
      intro l
      refine Fin.succAboveCases r₁ hx (fun j => ?_) l
      obtain ⟨p, hp_monic, hp_eval⟩ :=
        Algebra.IsIntegral.isIntegral (R := k) (Ideal.Quotient.mk m₁ (X j))
      let d := p.natDegree
      have hpeval_mem : Polynomial.aeval (X j : MvPolynomial (Fin M) k) p ∈ m₁ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcomm : Ideal.Quotient.mkₐ k m₁ (Polynomial.aeval (X j) p) =
            Polynomial.aeval (Ideal.Quotient.mkₐ k m₁ (X j)) p := by
          rw [Polynomial.aeval_algHom_apply]
        change Ideal.Quotient.mkₐ k m₁ (Polynomial.aeval (X j) p) = 0
        rw [hcomm]
        exact hp_eval
      let H : MvPolynomial (Fin (M + 1)) k :=
        ∑ n ∈ Finset.range (d + 1),
          C (p.coeff n) * X (r₁.succAbove j) ^ n * X r₁ ^ (d - n)
      have hH_hom : H.IsHomogeneous d := by
        refine IsHomogeneous.sum _ _ _ fun n hn => ?_
        have hle_n : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have h1 := (isHomogeneous_C (Fin (M + 1)) (p.coeff n)).mul
          (isHomogeneous_X_pow (r₁.succAbove j) n)
        rw [zero_add] at h1
        have h2 := h1.mul (isHomogeneous_X_pow r₁ (d - n))
        rwa [Nat.add_sub_of_le hle_n] at h2
      have hH_dehom : TauCeti.dehomogenize r₁ H = Polynomial.aeval (X j) p := by
        simp only [H, map_sum, map_mul, map_pow, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, one_pow, mul_one]
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Algebra.smul_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      have hH_mem : H ∈ (Ideal.homogenization m₂ r₂).toIdeal :=
        hle ((Ideal.mem_homogenization_iff_of_isHomogeneous hH_hom).mpr
          (hH_dehom.symm ▸ hpeval_mem))
      have hlow : ∑ n ∈ Finset.range d,
          C (p.coeff n) * X (r₁.succAbove j) ^ n * X r₁ ^ (d - n) ∈
          (Ideal.homogenization m₂ r₂).toIdeal := by
        refine Ideal.sum_mem _ fun n hn => ?_
        have hlt : n < d := Finset.mem_range.mp hn
        have hpow : X r₁ ^ (d - n) ∈ (Ideal.homogenization m₂ r₂).toIdeal := by
          have : d - n = (d - n - 1) + 1 := by omega
          rw [this, pow_succ]
          exact Ideal.mul_mem_left _ _ hx
        exact Ideal.mul_mem_left _ _ hpow
      have htop_mem : C (p.coeff d) * X (r₁.succAbove j) ^ d * X r₁ ^ (d - d) ∈
          (Ideal.homogenization m₂ r₂).toIdeal := by
        have hsplit : H = (∑ n ∈ Finset.range d,
            C (p.coeff n) * X (r₁.succAbove j) ^ n * X r₁ ^ (d - n)) +
            C (p.coeff d) * X (r₁.succAbove j) ^ d * X r₁ ^ (d - d) :=
          Finset.sum_range_succ _ d
        rw [hsplit] at hH_mem
        simpa using Ideal.sub_mem _ hH_mem hlow
      have hcoeff : p.coeff d = 1 := hp_monic.leadingCoeff
      simp only [hcoeff, map_one, one_mul, Nat.sub_self, pow_zero, mul_one] at htop_mem
      exact (isPrime_homogIdeal r₂ m₂).mem_of_pow_mem d htop_mem
    exact X_notMem_homogIdeal r₂ hm₂.ne_top (hall r₂)
  · have hmap_ne_top : (Ideal.homogenization m₂ r₂).toIdeal.map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) r₁)) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one] at htop
      have h1_mem : (1 : MvPolynomial (Fin M) k) ∈
          (Ideal.homogenization m₂ r₂).toIdeal.map
            (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) r₁)) := htop
      rw [Ideal.mem_map_iff_of_surjective
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) r₁))
        (fun p => ⟨rename r₁.succAbove p,
          TauCeti.dehomogenize_rename_succAbove r₁ p⟩)] at h1_mem
      obtain ⟨F, hF_mem, hF_eq⟩ := h1_mem
      let N := F.totalDegree
      let G : MvPolynomial (Fin (M + 1)) k :=
        ∑ d ∈ Finset.range (N + 1), homogeneousComponent d F * X r₁ ^ (N - d)
      have hG_hom : G.IsHomogeneous N := by
        refine IsHomogeneous.sum _ _ _ fun d hd => ?_
        have hle_d : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have h := (homogeneousComponent_isHomogeneous d F).mul (isHomogeneous_X_pow r₁ (N - d))
        rwa [Nat.add_sub_of_le hle_d] at h
      have hG_mem : G ∈ (Ideal.homogenization m₂ r₂).toIdeal :=
        Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _
          (homogeneousComponent_mem_of_mem (Ideal.homogenization m₂ r₂).isHomogeneous hF_mem d)
      have hG_dehom : TauCeti.dehomogenize r₁ G = 1 := by
        simp only [G, map_sum, map_mul, map_pow, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_same, one_pow, mul_one]
        rw [← map_sum, sum_homogeneousComponent F]
        exact hF_eq
      have hG_eq : G = X r₁ ^ N :=
        TauCeti.dehomogenize_injOn r₁ N hG_hom (isHomogeneous_X_pow r₁ N) (by
          rw [hG_dehom, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow])
      rw [hG_eq] at hG_mem
      exact hx ((isPrime_homogIdeal r₂ m₂).mem_of_pow_mem N hG_mem)
    have hm1_le : m₁ ≤ (Ideal.homogenization m₂ r₂).toIdeal.map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) r₁)) := by
      rw [← Ideal.map_dehomogenize_homogenization (J := m₁) (i := r₁)]
      exact Ideal.map_mono hle
    have hm1_eq : m₁ = (Ideal.homogenization m₂ r₂).toIdeal.map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) r₁)) :=
      hm₁.eq_of_le hmap_ne_top hm1_le
    apply le_antisymm hle
    change Ideal.homogenization m₂ r₂ ≤ Ideal.homogenization m₁ r₁
    rw [Ideal.le_homogenization_iff, hm1_eq]

end HomogIdeal

/-! ### 2. Effective Point Counting via Noether Normalization -/

section PointCounting

variable {k : Type u} [Field k]

/-- For a finite-type `k`-algebra `A` with `ringKrullDim A ≤ d`, there exists a constant `N`
(independent of the finite field extension `L / k`) such that
`Nat.card (A →ₐ[k] L) ≤ N * (Nat.card L) ^ d`. -/
theorem card_algHom_le_of_ringKrullDim_le {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {d : ℕ} (hdim : ringKrullDim A ≤ d) :
    ∃ N : ℕ, ∀ (L : Type v) [Field L] [Finite L] [Algebra k L],
      Finite (A →ₐ[k] L) ∧ Nat.card (A →ₐ[k] L) ≤ N * Nat.card L ^ d := by
  classical
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨0, fun L _ _ _ => ?_⟩
    have hE : IsEmpty (A →ₐ[k] L) := ⟨fun φ => zero_ne_one (α := L) (by
      rw [← map_zero φ, ← map_one φ, Subsingleton.elim (0 : A) 1])⟩
    exact ⟨inferInstance, by simp⟩
  · obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg k A
    let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
    have _ : FaithfulSMul (MvPolynomial (Fin s) k) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg_inj
    have _ : Module.Finite (MvPolynomial (Fin s) k) A := hg_fin
    have _ : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := Algebra.IsIntegral.of_finite _ _
    have hs_le : s ≤ d := by
      have hdim_eq : ringKrullDim A = s := by
        rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := MvPolynomial (Fin s) k),
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin]
      rw [hdim_eq] at hdim
      exact_mod_cast hdim
    obtain ⟨nGen, gen, hgen⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) k) (M := A)
    refine ⟨nGen, fun L _ _ _ => ?_⟩
    let res : (A →ₐ[k] L) → (Fin s → L) := fun φ i => φ (g (X i))
    have hfib : ∀ v : Fin s → L,
        Finite {φ : A →ₐ[k] L // res φ = v} ∧
          Nat.card {φ : A →ₐ[k] L // res φ = v} ≤ nGen := by
      intro v
      let ψ : MvPolynomial (Fin s) k →ₐ[k] L := aeval v
      let p : Ideal (MvPolynomial (Fin s) k) := RingHom.ker ψ.toRingHom
      let κ := MvPolynomial (Fin s) k ⧸ p
      let ι : κ →ₐ[k] L := Ideal.Quotient.liftₐ p ψ fun _ hx => hx
      have hι_inj : Function.Injective ι :=
        RingHom.kerLift_injective ψ.toRingHom
      have _ : IsDomain κ := hι_inj.isDomain ι.toRingHom
      have _ : Finite κ := Finite.of_injective ι hι_inj
      let _ : Fintype κ := Fintype.ofFinite κ
      let _ : Field κ := Fintype.fieldOfDomain κ
      let _ : Algebra κ L := ι.toRingHom.toAlgebra
      let q : Ideal A := p.map g.toRingHom
      let B := A ⧸ q
      let gbar : κ →+* B := Ideal.quotientMap q g.toRingHom (fun _ hx => Ideal.mem_map_of_mem _ hx)
      let _ : Algebra κ B := gbar.toAlgebra
      have hspan : Submodule.span κ (Set.range (fun j : Fin nGen => Ideal.Quotient.mk q (gen j))) =
          ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have ha : a ∈ Submodule.span (MvPolynomial (Fin s) k) (Set.range gen) := by
          rw [hgen]; trivial
        refine Submodule.span_induction (p := fun x _ => Ideal.Quotient.mk q x ∈
            Submodule.span κ (Set.range fun j => Ideal.Quotient.mk q (gen j))) ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨j, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        · intro r x _ hx
          have hsmul : Ideal.Quotient.mk q (r • x) =
              (Ideal.Quotient.mk p r) • Ideal.Quotient.mk q x := by
            change Ideal.Quotient.mk q (g r * x) = gbar (Ideal.Quotient.mk p r) *
              Ideal.Quotient.mk q x
            rw [map_mul]
            rfl
          rw [hsmul]
          exact Submodule.smul_mem _ _ hx
      have _ : Module.Finite κ B :=
        Module.Finite.of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range _))
      have hfinrank : Module.finrank κ B ≤ nGen := by
        have hle := finrank_span_le_card
          (R := κ) (M := B) (Set.range fun j : Fin nGen => Ideal.Quotient.mk q (gen j))
        rw [hspan, finrank_top] at hle
        have hcard_le : (Set.range fun j : Fin nGen => Ideal.Quotient.mk q (gen j)).toFinset.card ≤
            nGen := by
          have hsub : (Set.range fun j : Fin nGen => Ideal.Quotient.mk q (gen j)).toFinset ⊆
              Finset.univ.image (fun j : Fin nGen => Ideal.Quotient.mk q (gen j)) := by
            intro x hx
            rw [Set.mem_toFinset] at hx
            obtain ⟨j, rfl⟩ := hx
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        exact hle.trans hcard_le
      let toHom : {φ : A →ₐ[k] L // res φ = v} → (B →ₐ[κ] L) := fun ⟨φ, hφ⟩ =>
        have hcomp : φ.comp g = ψ := by
          apply MvPolynomial.algHom_ext
          intro i
          simpa [ψ, res] using congrFun hφ i
        have hker : q ≤ RingHom.ker φ.toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr
          change φ (g r) = 0
          exact (AlgHom.congr_fun hcomp r).trans hr
        { Ideal.Quotient.lift q φ.toRingHom hker with
          commutes' := fun c => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            change φ (g r) = ψ r
            exact AlgHom.congr_fun hcomp r }
      have htoHom_inj : Function.Injective toHom := by
        rintro ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq
        apply Subtype.ext
        ext a
        exact AlgHom.congr_fun heq (Ideal.Quotient.mk q a)
      have _ : Finite (B →ₐ[κ] L) := Finite.algHom κ B L
      refine ⟨Finite.of_injective toHom htoHom_inj, ?_⟩
      exact (Nat.card_le_card_of_injective toHom htoHom_inj).trans
        ((card_algHom_le_finrank κ B L).trans hfinrank)
    let _ : Fintype (Fin s → L) := Fintype.ofFinite _
    have _ : ∀ v, Finite {φ : A →ₐ[k] L // res φ = v} := fun v => (hfib v).1
    let e : (A →ₐ[k] L) ≃ Σ v : Fin s → L, {φ : A →ₐ[k] L // res φ = v} :=
      (Equiv.sigmaFiberEquiv res).symm
    have _ : Finite (A →ₐ[k] L) := Finite.of_equiv _ e.symm
    let _ : Fintype (A →ₐ[k] L) := Fintype.ofFinite _
    let _ : ∀ v, Fintype {φ : A →ₐ[k] L // res φ = v} := fun v => Fintype.ofFinite _
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc ∑ v : Fin s → L, Fintype.card {φ : A →ₐ[k] L // res φ = v}
        ≤ ∑ _v : Fin s → L, nGen :=
          Finset.sum_le_sum fun v _ => by
            rw [← Nat.card_eq_fintype_card]; exact (hfib v).2
      _ = Fintype.card (Fin s → L) * nGen := by simp
      _ = nGen * Nat.card L ^ s := by
          rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, mul_comm]
      _ ≤ nGen * Nat.card L ^ d :=
          Nat.mul_le_mul_left nGen (Nat.pow_le_pow_right Nat.card_pos hs_le)

/-- Over a finite field `k`, the number of maximal ideals `m` of a finite-type `k`-algebra `A`
with `ringKrullDim A ≤ d` and residue-field degree `e` is at most `N * (Nat.card k) ^ (d * e)`,
with `N` independent of `e`. -/
theorem card_maxIdeal_finrank_le [Finite k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {d : ℕ} (hdim : ringKrullDim A ≤ d) :
    ∃ N : ℕ, ∀ e : ℕ, 0 < e →
      Finite {m : Ideal A // m.IsMaximal ∧ Module.finrank k (A ⧸ m) = e} ∧
      Nat.card {m : Ideal A // m.IsMaximal ∧ Module.finrank k (A ⧸ m) = e} ≤
        N * Nat.card k ^ (d * e) := by
  obtain ⟨N, hN⟩ := card_algHom_le_of_ringKrullDim_le.{u, 0} (k := k) (A := A) hdim
  refine ⟨N, fun e he => ?_⟩
  let p := ringChar k
  have hp_ne : p ≠ 0 := by
    intro h0
    have _ : CharP k 0 := h0 ▸ ringChar.charP k
    have _ : CharZero k := CharP.charP_to_charZero k
    have _ : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact not_finite k
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right hp_ne
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP k p := ringChar.charP k
  have _ : NeZero e := ⟨he.ne'⟩
  let L := FiniteField.Extension k p e
  obtain ⟨hfinL, hcardL⟩ := hN L
  let toHom : {m : Ideal A // m.IsMaximal ∧ Module.finrank k (A ⧸ m) = e} → (A →ₐ[k] L) :=
    fun ⟨m, hm_max, hm_deg⟩ =>
      let _ : Field (A ⧸ m) := Ideal.Quotient.field m
      (FiniteField.algEquivExtension k p e (A ⧸ m) hm_deg).toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  have hinj : Function.Injective toHom := by
    rintro ⟨m₁, hm₁_max, hm₁_deg⟩ ⟨m₂, hm₂_max, hm₂_deg⟩ heq
    apply Subtype.ext
    change m₁ = m₂
    have hker : ∀ (m : Ideal A) (hm : m.IsMaximal) (hd : Module.finrank k (A ⧸ m) = e),
        RingHom.ker (toHom ⟨m, hm, hd⟩).toRingHom = m := fun m hm hd => by
      let _ : Field (A ⧸ m) := Ideal.Quotient.field m
      ext a
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, toHom,
        AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
        map_eq_zero_iff _ (FiniteField.algEquivExtension k p e (A ⧸ m) hd).injective,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [← hker m₁ hm₁_max hm₁_deg, ← hker m₂ hm₂_max hm₂_deg, heq]
  refine ⟨Finite.of_injective toHom hinj, ?_⟩
  calc Nat.card {m : Ideal A // m.IsMaximal ∧ Module.finrank k (A ⧸ m) = e}
      ≤ Nat.card (A →ₐ[k] L) := Nat.card_le_card_of_injective toHom hinj
    _ ≤ N * Nat.card L ^ d := hcardL
    _ = N * (Nat.card k ^ e) ^ d := by rw [FiniteField.natCard_extension]
    _ = N * Nat.card k ^ (d * e) := by rw [← pow_mul, mul_comm e d]

end PointCounting

/-! ### 3. Degree Filtration and Homogeneous Jet Interpolation -/

section FiltrationAndInterpolation

variable {k : Type u} [Field k]

theorem restrictTotalDegree_eq_sup_homogeneousSubmodule (M t : ℕ) :
    restrictTotalDegree (Fin M) k t =
      ⨆ d ∈ Finset.range (t + 1), homogeneousSubmodule (Fin M) k d := by
  apply le_antisymm
  · intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [← sum_homogeneousComponent p]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hle : d ≤ t := by
      have h1 : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact h1.trans hp
    exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) (homogeneousComponent_mem d p))
  · refine iSup₂_le fun d hd => ?_
    intro p hp
    have hdt : d ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mem_restrictTotalDegree]
    exact (hp.totalDegree_le).trans hdt

private theorem filtration_eq_top_of_eq_succ {M : ℕ} (Q : Ideal (MvPolynomial (Fin M) k))
    (t : ℕ)
    (heq : (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap =
      (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap) :
    (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap = ⊤ := by
  let W : ℕ → Submodule k (MvPolynomial (Fin M) k ⧸ Q) :=
    fun s => (restrictTotalDegree (Fin M) k s).map (Ideal.Quotient.mkₐ k Q).toLinearMap
  have hmulX : ∀ (i : Fin M) (x : MvPolynomial (Fin M) k ⧸ Q), x ∈ W t →
      Ideal.Quotient.mk Q (X i) * x ∈ W t := by
    intro i x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    change Ideal.Quotient.mk Q (X i) * Ideal.Quotient.mk Q p ∈ W t
    rw [← map_mul]
    change Ideal.Quotient.mk Q (X i * p) ∈
      (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap
    rw [heq]
    refine Submodule.mem_map.mpr ⟨X i * p, ?_, rfl⟩
    rw [mem_restrictTotalDegree] at hp ⊢
    exact (totalDegree_mul (X i) p).trans (by rw [totalDegree_X]; omega)
  have hle : ∀ n : ℕ, W n ≤ W t := by
    intro n
    induction n with
    | zero => exact Submodule.map_mono (restrictTotalDegree_mono (Fin M) k (Nat.zero_le t))
    | succ n ih =>
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
      rw [p.as_sum, map_sum]
      refine Submodule.sum_mem _ fun s hs => ?_
      have hs_deg : s.degree ≤ n + 1 := (le_totalDegree hs).trans hp
      by_cases h0 : s = 0
      · subst h0
        rw [monomial_zero']
        refine Submodule.mem_map.mpr ⟨C (p.coeff 0), ?_, rfl⟩
        rw [mem_restrictTotalDegree, totalDegree_C]; exact Nat.zero_le t
      · obtain ⟨i, hi⟩ : ∃ i, 0 < s i := by
          by_contra hall
          push Not at hall
          apply h0
          ext i
          exact Nat.eq_zero_of_le_zero (hall i)
        let s' := s - Finsupp.single i 1
        have hs_eq : s = Finsupp.single i 1 + s' := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [s']; omega
          · simp [s', hji]
        have hs'_deg : s'.degree ≤ n := by
          have hdeg_add : s.degree = 1 + s'.degree := by
            rw [hs_eq, map_add, Finsupp.degree_single]
          omega
        have hmon : monomial s (p.coeff s) = X i * monomial s' (p.coeff s) := by
          rw [hs_eq, X, monomial_mul_monomial, one_mul]
        change Ideal.Quotient.mk Q (monomial s (p.coeff s)) ∈ W t
        rw [hmon, map_mul]
        exact hmulX i _ (ih (Submodule.mem_map.mpr ⟨monomial s' (p.coeff s),
          (mem_restrictTotalDegree (Fin M) n _).mpr ((totalDegree_monomial_le s' _).trans hs'_deg),
          rfl⟩))
  rw [eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact hle p.totalDegree
    (Submodule.mem_map.mpr ⟨p, (mem_restrictTotalDegree (Fin M) _ p).mpr (le_refl _), rfl⟩)

/-- If `k[Y₀, …, Y_{M-1}] ⧸ Q` is infinite-dimensional over `k` and `Q` is proper, the image of
polynomials of total degree `≤ t` has dimension at least `t + 1`. -/
theorem finrank_filtration_ge_of_not_finite {M : ℕ} {Q : Ideal (MvPolynomial (Fin M) k)}
    (hQ : Q ≠ ⊤) (hinf : ¬ Module.Finite k (MvPolynomial (Fin M) k ⧸ Q)) (t : ℕ) :
    t + 1 ≤ Module.finrank k
      ((restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap) := by
  induction t with
  | zero =>
    have h1 : (1 : MvPolynomial (Fin M) k ⧸ Q) ∈
        (restrictTotalDegree (Fin M) k 0).map (Ideal.Quotient.mkₐ k Q).toLinearMap :=
      Submodule.mem_map.mpr ⟨1, by simp [mem_restrictTotalDegree], map_one (Ideal.Quotient.mkₐ k Q)⟩
    have hne : (1 : MvPolynomial (Fin M) k ⧸ Q) ≠ 0 := fun h =>
      hQ ((Ideal.eq_top_iff_one Q).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have hnt : Nontrivial
        ((restrictTotalDegree (Fin M) k 0).map (Ideal.Quotient.mkₐ k Q).toLinearMap) :=
      ⟨⟨1, h1⟩, 0, fun h => hne (congrArg Subtype.val h)⟩
    exact Module.finrank_pos
  | succ t ih =>
    have hle : (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap ≤
        (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap :=
      Submodule.map_mono (restrictTotalDegree_mono (Fin M) k (Nat.le_succ t))
    have hlt : (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap <
        (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap := by
      refine lt_of_le_of_ne hle fun heq => hinf ?_
      have htop := filtration_eq_top_of_eq_succ Q t heq
      have hfg :
          ((restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap).FG :=
        (Module.Finite.iff_fg.mp
          (inferInstance : Module.Finite k (restrictTotalDegree (Fin M) k t))).map _
      exact Module.Finite.of_fg_top (htop ▸ hfg)
    have hlt_rk := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- If `k[Y₀, …, Y_{M-1}] ⧸ Q` is finite-dimensional over `k` and `Q ≠ ⊤`, the image of
polynomials of total degree `≤ t` has dimension at least `min (t + 1) (finrank k (k[Y] ⧸ Q))`. -/
theorem finrank_filtration_ge_of_finite {M : ℕ} {Q : Ideal (MvPolynomial (Fin M) k)}
    (hQ : Q ≠ ⊤) [Module.Finite k (MvPolynomial (Fin M) k ⧸ Q)] (t : ℕ) :
    min (t + 1) (Module.finrank k (MvPolynomial (Fin M) k ⧸ Q)) ≤
      Module.finrank k
        ((restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap) := by
  induction t with
  | zero =>
    have h1 : (1 : MvPolynomial (Fin M) k ⧸ Q) ∈
        (restrictTotalDegree (Fin M) k 0).map (Ideal.Quotient.mkₐ k Q).toLinearMap :=
      Submodule.mem_map.mpr ⟨1, by simp [mem_restrictTotalDegree], map_one (Ideal.Quotient.mkₐ k Q)⟩
    have hne : (1 : MvPolynomial (Fin M) k ⧸ Q) ≠ 0 := fun h =>
      hQ ((Ideal.eq_top_iff_one Q).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have hnt : Nontrivial
        ((restrictTotalDegree (Fin M) k 0).map (Ideal.Quotient.mkₐ k Q).toLinearMap) :=
      ⟨⟨1, h1⟩, 0, fun h => hne (congrArg Subtype.val h)⟩
    have hpos : 0 < Module.finrank k
        ((restrictTotalDegree (Fin M) k 0).map (Ideal.Quotient.mkₐ k Q).toLinearMap) :=
      Module.finrank_pos
    exact le_trans (min_le_left 1 _) hpos
  | succ t ih =>
    have hle : (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap ≤
        (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap :=
      Submodule.map_mono (restrictTotalDegree_mono (Fin M) k (Nat.le_succ t))
    by_cases heq :
        (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap =
          (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap
    · have htop := filtration_eq_top_of_eq_succ Q t heq
      rw [← heq, htop, finrank_top]
      exact min_le_right _ _
    · have hlt : (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k Q).toLinearMap <
          (restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap :=
        lt_of_le_of_ne hle heq
      have hlt_rk := Submodule.finrank_lt_finrank_of_lt hlt
      have hle_tot := Submodule.finrank_le
        ((restrictTotalDegree (Fin M) k (t + 1)).map (Ideal.Quotient.mkₐ k Q).toLinearMap)
      omega

/-- Every residue class modulo a maximal ideal `m` of degree `≤ t + 1` is represented by a
polynomial of total degree `≤ t`. -/
theorem surjective_mk_degreeLE_of_finrank_le {M : ℕ} {m : Ideal (MvPolynomial (Fin M) k)}
    [hm : m.IsMaximal] {t : ℕ}
    (hdeg : Module.finrank k (MvPolynomial (Fin M) k ⧸ m) ≤ t + 1) :
    (restrictTotalDegree (Fin M) k t).map (Ideal.Quotient.mkₐ k m).toLinearMap = ⊤ := by
  have _ : Module.Finite k (MvPolynomial (Fin M) k ⧸ m) := finite_quotient_of_isMaximal m
  have hge := finrank_filtration_ge_of_finite hm.ne_top t
  rw [min_eq_right hdeg] at hge
  exact Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hge)

/-- **Homogeneous prime avoidance**: given any finite set `S` of homogeneous prime ideals of
`k[X₀, …, X_M]`, each omitting some coordinate `X_r`, there exists a positive-degree homogeneous
polynomial avoiding every `P ∈ S`. -/
theorem exists_homogeneous_notMem_finset {M : ℕ}
    (S : Finset (HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)))
    (hprime : ∀ P ∈ S, P.toIdeal.IsPrime)
    (hmiss : ∀ P ∈ S, ∃ r : Fin (M + 1), X r ∉ P.toIdeal) :
    ∃ (d : ℕ) (L : MvPolynomial (Fin (M + 1)) k),
      0 < d ∧ L.IsHomogeneous d ∧ ∀ P ∈ S, L ∉ P.toIdeal := by
  classical
  suffices H : ∀ n : ℕ, ∀ S : Finset (HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)),
      S.card ≤ n → (∀ P ∈ S, P.toIdeal.IsPrime) →
      (∀ P ∈ S, ∃ r : Fin (M + 1), X r ∉ P.toIdeal) →
      ∃ (d : ℕ) (L : MvPolynomial (Fin (M + 1)) k),
        0 < d ∧ L.IsHomogeneous d ∧ ∀ P ∈ S, L ∉ P.toIdeal from
    H S.card S le_rfl hprime hmiss
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    have hE : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hE
    exact ⟨1, X 0, one_pos, isHomogeneous_X k 0, by simp⟩
  | succ n ih =>
    intro S hcard hprime hmiss
    rcases S.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · exact ⟨1, X 0, one_pos, isHomogeneous_X k 0, by simp⟩
    let S' := S.erase P
    have hS'_card : S'.card ≤ n := by
      have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hP
      have h2 : 0 < S.card := Finset.card_pos.mpr ⟨P, hP⟩
      omega
    by_cases hle : ∃ Q ∈ S', P.toIdeal ≤ Q.toIdeal
    · obtain ⟨Q, hQ, hPQ⟩ := hle
      obtain ⟨d, L, hd, hL_hom, hL_not⟩ := ih S' hS'_card
        (fun R hR => hprime R (Finset.mem_of_mem_erase hR))
        (fun R hR => hmiss R (Finset.mem_of_mem_erase hR))
      refine ⟨d, L, hd, hL_hom, fun R hR => ?_⟩
      by_cases hRP : R = P
      · rcases hRP with rfl; exact fun hmem => hL_not Q hQ (hPQ hmem)
      · exact hL_not R (Finset.mem_erase.mpr ⟨hRP, hR⟩)
    · by_cases hge : ∃ Q ∈ S', Q.toIdeal ≤ P.toIdeal
      · obtain ⟨Q, hQ, hQP⟩ := hge
        have hQS : Q ∈ S := Finset.mem_of_mem_erase hQ
        let T := S.erase Q
        have hT_card : T.card ≤ n := by
          have h1 : T.card = S.card - 1 := Finset.card_erase_of_mem hQS
          have h2 : 0 < S.card := Finset.card_pos.mpr ⟨Q, hQS⟩
          omega
        obtain ⟨d, L, hd, hL_hom, hL_not⟩ := ih T hT_card
          (fun R hR => hprime R (Finset.mem_of_mem_erase hR))
          (fun R hR => hmiss R (Finset.mem_of_mem_erase hR))
        refine ⟨d, L, hd, hL_hom, fun R hR => ?_⟩
        by_cases hRQ : R = Q
        · rcases hRQ with rfl
          have hPT : P ∈ T := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hQ).1.symm, hP⟩
          exact fun hmem => hL_not P hPT (hQP hmem)
        · exact hL_not R (Finset.mem_erase.mpr ⟨hRQ, hR⟩)
      · push Not at hle hge
        obtain ⟨dF, F, hdF, hF_hom, hF_not⟩ := ih S' hS'_card
          (fun R hR => hprime R (Finset.mem_of_mem_erase hR))
          (fun R hR => hmiss R (Finset.mem_of_mem_erase hR))
        by_cases hFP : F ∉ P.toIdeal
        · refine ⟨dF, F, hdF, hF_hom, fun R hR => ?_⟩
          by_cases hRP : R = P
          · rcases hRP with rfl; exact hFP
          · exact hF_not R (Finset.mem_erase.mpr ⟨hRP, hR⟩)
        · push Not at hFP
          have hpick : ∀ Q ∈ S', ∃ (eQ : ℕ) (H : MvPolynomial (Fin (M + 1)) k),
              H.IsHomogeneous eQ ∧ H ∈ Q.toIdeal ∧ H ∉ P.toIdeal := by
            intro Q hQ
            have hnotle := hge Q hQ
            rw [not_le_iff_exists_mem_notMem] at hnotle
            obtain ⟨f, hfQ, hfP⟩ := hnotle
            have hex : ∃ d, homogeneousComponent d f ∉ P.toIdeal := by
              by_contra hall
              push Not at hall
              apply hfP
              rw [← sum_homogeneousComponent f]
              exact Ideal.sum_mem _ fun d _ => hall d
            obtain ⟨d, hdP⟩ := hex
            exact ⟨d, homogeneousComponent d f, homogeneousComponent_isHomogeneous d f,
              homogeneousComponent_mem_of_mem Q.isHomogeneous hfQ d, hdP⟩
          choose eQ HQ hHQ_hom hHQ_Q hHQ_P using hpick
          obtain ⟨rP, hrP⟩ := hmiss P hP
          let dG := 1 + ∑ Q ∈ S'.attach, eQ Q.val Q.property
          let G := X rP * ∏ Q ∈ S'.attach, HQ Q.val Q.property
          have hdG : 0 < dG := by omega
          have hG_hom : G.IsHomogeneous dG :=
            (isHomogeneous_X k rP).mul
                (IsHomogeneous.prod _ _ _ fun Q _ => hHQ_hom Q.val Q.property)
          have hG_notP : G ∉ P.toIdeal := by
            have hprod_not : ∏ Q ∈ S'.attach, HQ Q.val Q.property ∉ P.toIdeal := fun hmem => by
              obtain ⟨Q, _, hQmem⟩ := ((hprime P hP).prod_mem_iff).mp hmem
              exact hHQ_P Q.val Q.property hQmem
            exact (hprime P hP).mul_notMem hrP hprod_not
          have hG_Q : ∀ Q ∈ S', G ∈ Q.toIdeal := fun Q hQ => by
            have hmem : ⟨Q, hQ⟩ ∈ S'.attach := Finset.mem_attach _ _
            rw [show G = X rP * (HQ Q hQ * ∏ R ∈ S'.attach.erase ⟨Q, hQ⟩, HQ R.val R.property) by
              dsimp only [G]; rw [← Finset.mul_prod_erase _ _ hmem]]
            exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hHQ_Q Q hQ))
          let L := F ^ dG + G ^ dF
          have hL_hom : L.IsHomogeneous (dF * dG) := by
            refine (hF_hom.pow dG).add ?_
            rw [mul_comm]
            exact hG_hom.pow dF
          refine ⟨dF * dG, L, Nat.mul_pos hdF hdG, hL_hom, fun R hR => ?_⟩
          by_cases hRP : R = P
          · rw [hRP]
            intro hmem
            have hFpow : F ^ dG ∈ P.toIdeal := by
              obtain ⟨dG', hdG'⟩ := Nat.exists_eq_succ_of_ne_zero hdG.ne'
              rw [hdG', pow_succ]; exact Ideal.mul_mem_left _ _ hFP
            have hGpow : G ^ dF ∈ P.toIdeal := by
              simpa [L] using Ideal.sub_mem _ hmem hFpow
            exact hG_notP ((hprime P hP).mem_of_pow_mem dF hGpow)
          · have hRS' : R ∈ S' := Finset.mem_erase.mpr ⟨hRP, hR⟩
            intro hmem
            have hGpow : G ^ dF ∈ R.toIdeal := by
              obtain ⟨dF', hdF'⟩ := Nat.exists_eq_succ_of_ne_zero hdF.ne'
              rw [hdF', pow_succ]; exact Ideal.mul_mem_left _ _ (hG_Q R hRS')
            have hFpow : F ^ dG ∈ R.toIdeal := by
              simpa [L] using Ideal.sub_mem _ hmem hGpow
            exact hF_not R hRS' ((hprime R hR).mem_of_pow_mem dG hFpow)

/-- **Simultaneous homogeneous nonvanishing and tangent-jet interpolation**: given a homogeneous
ideal `I_Z`, a positive modulus `p`, and finitely many pairwise distinct closed points
`(r a, m a)` split by `isSmooth`, with prescribed homogeneous `G a ∈ I_Z ∩ P_a` at smooth points
and `I_Z ⊄ P_a` at non-smooth points, there exists a homogeneous `H₁ ∈ I_Z` of degree `p * K > 0`
which is nonzero at every non-smooth point and whose affine gradient at every smooth point is a
nonzero scalar multiple (modulo `m a`) of the gradient of `G a`. -/
theorem exists_homogeneous_jet_interpolation {M A p : ℕ} (hp : 0 < p)
    (IZ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (r : Fin A → Fin (M + 1)) (m : Fin A → Ideal (MvPolynomial (Fin M) k))
    (hm : ∀ a, (m a).IsMaximal)
    (hdist : ∀ a b, a ≠ b →
      (Ideal.homogenization (m a) (r a)).toIdeal ≠ (Ideal.homogenization (m b) (r b)).toIdeal)
    (isSmooth : Fin A → Prop)
    (dG : ∀ a, isSmooth a → ℕ)
    (G : ∀ a, isSmooth a → MvPolynomial (Fin (M + 1)) k)
    (hG_hom : ∀ a ha, (G a ha).IsHomogeneous (dG a ha))
    (hG_IZ : ∀ a ha, G a ha ∈ IZ.toIdeal)
    (hG_mem : ∀ a ha, G a ha ∈ (Ideal.homogenization (m a) (r a)).toIdeal)
    (hout : ∀ a, ¬ isSmooth a → ¬ IZ.toIdeal ≤ (Ideal.homogenization (m a) (r a)).toIdeal) :
    ∃ (K : ℕ) (H₁ : MvPolynomial (Fin (M + 1)) k),
      0 < K ∧ H₁.IsHomogeneous (p * K) ∧ H₁ ∈ IZ.toIdeal ∧
      (∀ a, ¬ isSmooth a → H₁ ∉ (Ideal.homogenization (m a) (r a)).toIdeal) ∧
      (∀ a (ha : isSmooth a), H₁ ∈ (Ideal.homogenization (m a) (r a)).toIdeal ∧
        ∃ c : MvPolynomial (Fin M) k, c ∉ m a ∧
          ∀ j : Fin M, pderiv j (TauCeti.dehomogenize (r a) H₁) -
            c * pderiv j (TauCeti.dehomogenize (r a) (G a ha)) ∈ m a) := by
  classical
  let P : Fin A → HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) :=
    fun a => Ideal.homogenization (m a) (r a)
  have hP_prime : ∀ a, (P a).toIdeal.IsPrime := fun a => by
    have _ := hm a
    exact isPrime_homogIdeal (r a) (m a)
  have hGa_all : ∀ a : Fin A, ∃ (ea : ℕ) (Ga : MvPolynomial (Fin (M + 1)) k),
      Ga.IsHomogeneous ea ∧ Ga ∈ IZ.toIdeal ∧
      (∀ ha : isSmooth a, Ga = G a ha ∧ ea = dG a ha) ∧
      (¬ isSmooth a → Ga ∉ (P a).toIdeal) := by
    intro a
    by_cases ha : isSmooth a
    · exact ⟨dG a ha, G a ha, hG_hom a ha, hG_IZ a ha, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd ha h⟩
    · have hnotle := hout a ha
      rw [not_le_iff_exists_mem_notMem] at hnotle
      obtain ⟨f, hfIZ, hfPa⟩ := hnotle
      have hex : ∃ d, homogeneousComponent d f ∉ (P a).toIdeal := by
        by_contra hall
        push Not at hall
        apply hfPa
        rw [← sum_homogeneousComponent f]
        exact Ideal.sum_mem _ fun d _ => hall d
      obtain ⟨d, hd⟩ := hex
      exact ⟨d, homogeneousComponent d f, homogeneousComponent_isHomogeneous d f,
        homogeneousComponent_mem_of_mem IZ.isHomogeneous hfIZ d,
        fun h => absurd h ha, fun _ => hd⟩
  choose ea Ga hGa_hom hGa_IZ hGa_sm hGa_out using hGa_all
  have hsep : ∀ (a b : Fin A), b ≠ a → ∃ (uDeg : ℕ) (U : MvPolynomial (Fin (M + 1)) k),
      U.IsHomogeneous uDeg ∧ U ∈ (P b).toIdeal ∧ U ∉ (P a).toIdeal := by
    intro a b hba
    have hnotle : ¬ (P b).toIdeal ≤ (P a).toIdeal := fun hle => by
      have _ := hm a
      have _ := hm b
      exact hdist b a hba (eq_of_homogIdeal_le_homogIdeal_of_isMaximal hle)
    rw [not_le_iff_exists_mem_notMem] at hnotle
    obtain ⟨f, hfPb, hfPa⟩ := hnotle
    have hex : ∃ d, homogeneousComponent d f ∉ (P a).toIdeal := by
      by_contra hall
      push Not at hall
      apply hfPa
      rw [← sum_homogeneousComponent f]
      exact Ideal.sum_mem _ fun d _ => hall d
    obtain ⟨d, hd⟩ := hex
    exact ⟨d, homogeneousComponent d f, homogeneousComponent_isHomogeneous d f,
      homogeneousComponent_mem_of_mem (P b).isHomogeneous hfPb d, hd⟩
  choose uDeg U hU_hom hU_Pb hU_notPa using hsep
  let vDeg : Fin A → ℕ := fun a =>
    2 * ∑ b ∈ (Finset.univ.erase a).attach, uDeg a b.val (Finset.mem_erase.mp b.property).1
  let V : Fin A → MvPolynomial (Fin (M + 1)) k := fun a =>
    (∏ b ∈ (Finset.univ.erase a).attach, U a b.val (Finset.mem_erase.mp b.property).1) ^ 2
  have hV_hom : ∀ a, (V a).IsHomogeneous (vDeg a) := fun a => by
    have hprod : (∏ b ∈ (Finset.univ.erase a).attach,
        U a b.val (Finset.mem_erase.mp b.property).1).IsHomogeneous
        (∑ b ∈ (Finset.univ.erase a).attach, uDeg a b.val (Finset.mem_erase.mp b.property).1) :=
      IsHomogeneous.prod _ _ _ fun b _ => hU_hom a b.val (Finset.mem_erase.mp b.property).1
    have hpow := hprod.pow 2
    rwa [mul_comm] at hpow
  have hV_notPa : ∀ a, V a ∉ (P a).toIdeal := fun a hmem => by
    have hprod := (hP_prime a).mem_of_pow_mem 2 hmem
    obtain ⟨b, _, hb⟩ := ((hP_prime a).prod_mem_iff).mp hprod
    exact hU_notPa a b.val (Finset.mem_erase.mp b.property).1 hb
  let maxDeg := Finset.univ.sup fun a : Fin A => ea a + vDeg a
  let K := maxDeg + 1
  have hK_pos : 0 < K := Nat.succ_pos maxDeg
  have hle_pK : ∀ a : Fin A, ea a + vDeg a ≤ p * K := fun a => by
    have h1 : ea a + vDeg a ≤ maxDeg :=
      Finset.le_sup (f := fun a : Fin A => ea a + vDeg a) (Finset.mem_univ a)
    have h2 : maxDeg < K := Nat.lt_succ_self maxDeg
    have h3 : K ≤ p * K := Nat.le_mul_of_pos_left K hp
    omega
  let term : Fin A → MvPolynomial (Fin (M + 1)) k := fun a =>
    X (r a) ^ (p * K - (ea a + vDeg a)) * V a * Ga a
  have hterm_hom : ∀ a, (term a).IsHomogeneous (p * K) := fun a => by
    have h1 := (isHomogeneous_X_pow (r a) (p * K - (ea a + vDeg a))).mul (hV_hom a)
    have h2 := h1.mul (hGa_hom a)
    have heq : p * K - (ea a + vDeg a) + vDeg a + ea a = p * K := by
      have := hle_pK a; omega
    rwa [heq] at h2
  have hterm_IZ : ∀ a, term a ∈ IZ.toIdeal := fun a =>
    Ideal.mul_mem_left _ _ (hGa_IZ a)
  let H₁ : MvPolynomial (Fin (M + 1)) k := ∑ a : Fin A, term a
  have hH₁_hom : H₁.IsHomogeneous (p * K) := IsHomogeneous.sum _ _ _ fun a _ => hterm_hom a
  have hH₁_IZ : H₁ ∈ IZ.toIdeal := Ideal.sum_mem _ fun a _ => hterm_IZ a
  have hterm_mem_Pb : ∀ a b, b ≠ a → term a ∈ (P b).toIdeal := fun a b hba => by
    have hb_mem : ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩⟩ ∈
        (Finset.univ.erase a).attach := Finset.mem_attach _ _
    have hV_mem : V a ∈ (P b).toIdeal := by
      dsimp only [V]
      rw [← Finset.mul_prod_erase _ _ hb_mem, mul_pow]
      refine Ideal.mul_mem_right _ _ ?_
      rw [pow_two]
      exact Ideal.mul_mem_left _ _ (hU_Pb a b hba)
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hV_mem)
  refine ⟨K, H₁, hK_pos, hH₁_hom, hH₁_IZ, ?_, ?_⟩
  · intro a ha hmem
    have hrest : ∑ b ∈ Finset.univ.erase a, term b ∈ (P a).toIdeal :=
      Ideal.sum_mem _ fun b hb => hterm_mem_Pb b a (Finset.mem_erase.mp hb).1.symm
    have hta : term a ∈ (P a).toIdeal := by
      dsimp only [H₁] at hmem
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hmem
      simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hmem hrest
    have hX_not : X (r a) ^ (p * K - (ea a + vDeg a)) ∉ (P a).toIdeal := fun hpow =>
      X_notMem_homogIdeal (r a) (hm a).ne_top ((hP_prime a).mem_of_pow_mem _ hpow)
    have h1 := ((hP_prime a).mem_or_mem hta).resolve_right (hGa_out a ha)
    exact ((hP_prime a).mem_or_mem h1).elim hX_not (hV_notPa a)
  · intro a ha
    have hta_mem : term a ∈ (P a).toIdeal := by
      have hGa_eq := (hGa_sm a ha).1
      rw [show term a = X (r a) ^ (p * K - (ea a + vDeg a)) * V a * G a ha by rw [← hGa_eq]]
      exact Ideal.mul_mem_left _ _ (hG_mem a ha)
    have hH₁_mem : H₁ ∈ (P a).toIdeal := by
      dsimp only [H₁]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      exact Ideal.add_mem _ hta_mem
        (Ideal.sum_mem _ fun b hb => hterm_mem_Pb b a (Finset.mem_erase.mp hb).1.symm)
    refine ⟨hH₁_mem, TauCeti.dehomogenize (r a) (V a), ?_, ?_⟩
    · intro hc
      exact hV_notPa a
        ((Ideal.mem_homogenization_iff_of_isHomogeneous (hV_hom a)).mpr hc)
    · intro j
      have hsum_dehom : TauCeti.dehomogenize (r a) H₁ =
          TauCeti.dehomogenize (r a) (term a) +
            ∑ b ∈ Finset.univ.erase a, TauCeti.dehomogenize (r a) (term b) := by
        dsimp only [H₁]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), map_add, map_sum]
      rw [hsum_dehom, map_add, map_sum]
      have hrest_der : ∑ b ∈ Finset.univ.erase a,
          pderiv j (TauCeti.dehomogenize (r a) (term b)) ∈ m a := by
        refine Ideal.sum_mem _ fun b hb => ?_
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have ha_mem : ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩ ∈
            (Finset.univ.erase b).attach := Finset.mem_attach _ _
        let u0 := TauCeti.dehomogenize (r a) (U b a hab)
        have hu0 : u0 ∈ m a :=
          (Ideal.mem_homogenization_iff_of_isHomogeneous (hU_hom b a hab)).mp (hU_Pb b a hab)
        let w0 := TauCeti.dehomogenize (r a)
          (X (r b) ^ (p * K - (ea b + vDeg b)) *
            (∏ c ∈ (Finset.univ.erase b).attach.erase ⟨a, Finset.mem_erase.mpr
              ⟨hab, Finset.mem_univ a⟩⟩, U b c.val (Finset.mem_erase.mp c.property).1) ^ 2 * Ga b)
        have hfac : TauCeti.dehomogenize (r a) (term b) = u0 ^ 2 * w0 := by
          dsimp only [term, V, u0, w0]
          rw [← Finset.mul_prod_erase _ _ ha_mem, mul_pow]
          simp only [map_mul, map_pow]
          ring
        rw [hfac, pderiv_mul, pderiv_pow]
        have h1 : (2 : MvPolynomial (Fin M) k) * u0 ^ (2 - 1) * pderiv j u0 * w0 ∈ m a := by
          simp only [Nat.reduceSub, pow_one]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu0))
        have h2 : u0 ^ 2 * pderiv j w0 ∈ m a := by
          rw [pow_two]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu0)
        exact Ideal.add_mem _ h1 h2
      have hta_dehom : TauCeti.dehomogenize (r a) (term a) =
          TauCeti.dehomogenize (r a) (V a) * TauCeti.dehomogenize (r a) (G a ha) := by
        dsimp only [term]
        rw [(hGa_sm a ha).1, map_mul, map_mul, map_pow, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_same, one_pow, one_mul]
      rw [hta_dehom, pderiv_mul]
      have hga_mem : TauCeti.dehomogenize (r a) (G a ha) ∈ m a :=
        (Ideal.mem_homogenization_iff_of_isHomogeneous (hG_hom a ha)).mp (hG_mem a ha)
      have hterm1 : pderiv j (TauCeti.dehomogenize (r a) (V a)) *
          TauCeti.dehomogenize (r a) (G a ha) ∈ m a :=
        Ideal.mul_mem_left _ _ hga_mem
      have hsub : pderiv j (TauCeti.dehomogenize (r a) (V a)) *
            TauCeti.dehomogenize (r a) (G a ha) +
            TauCeti.dehomogenize (r a) (V a) *
              pderiv j (TauCeti.dehomogenize (r a) (G a ha)) +
            ∑ b ∈ Finset.univ.erase a, pderiv j (TauCeti.dehomogenize (r a) (term b)) -
            TauCeti.dehomogenize (r a) (V a) *
              pderiv j (TauCeti.dehomogenize (r a) (G a ha)) =
          pderiv j (TauCeti.dehomogenize (r a) (V a)) *
            TauCeti.dehomogenize (r a) (G a ha) +
            ∑ b ∈ Finset.univ.erase a, pderiv j (TauCeti.dehomogenize (r a) (term b)) := by
        ring
      rw [hsub]
      exact Ideal.add_mem _ hterm1 hrest_der

end FiltrationAndInterpolation

end AlgebraicGeometry.Parahoric
