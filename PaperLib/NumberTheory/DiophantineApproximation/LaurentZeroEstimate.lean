module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Binomial
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import PaperLib.LinearAlgebra.Submodule.FiniteUnion
import PaperLib.NumberTheory.DiophantineApproximation.LaurentBivar
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# Zero Estimate for the Laurent–Mignotte–Nesterenko Two-Logarithm Interpolation Determinant

This module proves the bivariate zero estimate on the sumset
$\Omega_{T_1}(a_1, a_2) + \Omega_{T_2}(a_1, a_2)$ for lifted-triangle polynomials and deduces the
existence of $N$ distinct lattice points with nonzero Baker-binomial interpolation determinant.

## Main results

* `LaurentZero.zero_estimate_liftedTri`: no nonzero lifted-triangle polynomial vanishes on
  $\Omega_{T_1} + \Omega_{T_2}$ when $\lvert \Omega_{T_1} \rvert \ge 2 M + 1$ and
  $\lvert \Omega_{T_2} \rvert \ge 2 (q M^2 + 2 M c_0) + 1$.
* `LaurentZero.exists_nonzero_interp_det`: existence of $N$ points in $\Omega_{T_1 + T_2}$ at which
  the Baker-binomial interpolation matrix has nonzero determinant over $E$.
-/

public section

open Polynomial Finset
open PaperLib.NumberTheory.DiophantineApproximation
  (translateBivar translateBivar_comp translateBivar_zero_one evalEval_translateBivar
    isPrimitive_translateBivar natDegree_translateBivar natDegree_coeff_translateBivar
    associated_of_associated_map_fractionRing translateBivar_associated_eq_of_pow_eq_one
    coeff_natDegree_le_of_mul_map_C_of_monotone coeff_natDegree_le_of_mul_map_C_of_antitone)
open scoped Matrix

namespace LaurentZero

/-! ### Full Zero Estimate on $\Omega_{T_1} + \Omega_{T_2}$ -/

/-- Over an infinite field `E`, given bivariate polynomials `Cσ σ` ($\sigma \in S$) where `Cσ σ₀`
has nonzero `e`-th coefficient and no listed factor divides every `(Cσ σ).map ι`, there exists an
`E`-linear combination `∑ σ ∈ S, μ σ • Cσ σ` with nonzero `e`-th coefficient avoiding every listed
factor. -/
private lemma exists_linComb_avoiding_factors {E : Type*} [Field E] [CharZero E]
    {α : Type*} (S : Finset α) (Cσ : α → (E[X])[X])
    (e : ℕ) (σ₀ : α) (hσ₀ : σ₀ ∈ S)
    (hdeg : ∀ σ ∈ S, (Cσ σ).natDegree = e) (hne₀ : (Cσ σ₀).coeff e ≠ 0)
    (facList : List ((RatFunc E)[X]))
    (hnot_all : ∀ j : Fin facList.length, ∃ σ ∈ S,
      ¬ (facList.get j ∣ (Cσ σ).map (algebraMap E[X] (RatFunc E)))) :
    ∃ (Q : (E[X])[X]) (μ : α → E),
      Q = ∑ σ ∈ S, Polynomial.C (Polynomial.C (μ σ)) * Cσ σ ∧
      Q.natDegree = e ∧ Q ≠ 0 ∧
      ∀ j : Fin facList.length,
        ¬ (facList.get j ∣ Q.map (algebraMap E[X] (RatFunc E))) := by
  classical
  let ι : E[X] →+* RatFunc E := algebraMap E[X] (RatFunc E)
  let linComb : (α → E) → (E[X])[X] := fun μ ↦
    ∑ σ ∈ S, Polynomial.C (Polynomial.C (μ σ)) * Cσ σ
  have hlin_add : ∀ μ₁ μ₂ : α → E, linComb (μ₁ + μ₂) = linComb μ₁ + linComb μ₂ := fun μ₁ μ₂ ↦ by
    dsimp only [linComb]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.add_apply, Polynomial.C_add, Polynomial.C_add, add_mul]
  have hlin_smul : ∀ (c : E) (μ : α → E),
      linComb (c • μ) = Polynomial.C (Polynomial.C c) * linComb μ := fun c μ ↦ by
    dsimp only [linComb]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, Polynomial.C_mul, mul_assoc]
  have hlin_zero : linComb 0 = 0 := by
    dsimp only [linComb]
    exact Finset.sum_eq_zero fun σ _ ↦ by simp
  let W_lead : Submodule E (α → E) :=
    { carrier := { μ | (linComb μ).coeff e = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        change (linComb (a + b)).coeff e = 0
        rw [hlin_add, Polynomial.coeff_add, ha, hb, add_zero]
      zero_mem' := by change (linComb 0).coeff e = 0; rw [hlin_zero, Polynomial.coeff_zero]
      smul_mem' := fun c {a} ha ↦ by
        change (linComb (c • a)).coeff e = 0
        rw [hlin_smul, Polynomial.coeff_C_mul, ha, mul_zero] }
  let W_fac : (RatFunc E)[X] → Submodule E (α → E) := fun G ↦
    { carrier := { μ | G ∣ (linComb μ).map ι }
      add_mem' := fun {a b} ha hb ↦ by
        change G ∣ (linComb (a + b)).map ι
        rw [hlin_add, Polynomial.map_add]; exact dvd_add ha hb
      zero_mem' := by
        change G ∣ (linComb 0).map ι; rw [hlin_zero, Polynomial.map_zero]; exact dvd_zero G
      smul_mem' := fun c {a} ha ↦ by
        change G ∣ (linComb (c • a)).map ι
        rw [hlin_smul, Polynomial.map_mul]; exact dvd_mul_of_dvd_right ha _ }
  let W_all : Fin (facList.length + 1) → Submodule E (α → E) := fun i ↦
    Fin.cases W_lead (fun j ↦ W_fac (facList.get j)) i
  have hW_proper : ∀ i, W_all i ≠ ⊤ := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro htop
      change W_lead = ⊤ at htop
      let δ₀ : α → E := fun σ ↦ if σ = σ₀ then 1 else 0
      have hmem : δ₀ ∈ W_lead := by rw [htop]; trivial
      have hlc : linComb δ₀ = Cσ σ₀ := by
        dsimp only [linComb, δ₀]
        rw [Finset.sum_eq_single σ₀]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd hσ₀ h
      change (linComb δ₀).coeff e = 0 at hmem
      rw [hlc] at hmem
      exact hne₀ hmem
    · intro j htop
      change W_fac (facList.get j) = ⊤ at htop
      obtain ⟨σ₁, hσ₁, hndvd⟩ := hnot_all j
      let δ₁ : α → E := fun σ ↦ if σ = σ₁ then 1 else 0
      have hmem : δ₁ ∈ W_fac (facList.get j) := by rw [htop]; trivial
      have hlc : linComb δ₁ = Cσ σ₁ := by
        dsimp only [linComb, δ₁]
        rw [Finset.sum_eq_single σ₁]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd hσ₁ h
      change facList.get j ∣ (linComb δ₁).map ι at hmem
      rw [hlc] at hmem
      exact hndvd hmem
  have hInf : Infinite E := Infinite.of_injective (Nat.cast : ℕ → E) Nat.cast_injective
  obtain ⟨μ, hμ⟩ := @Submodule.exists_notMem_of_ne_top E _ _ hInf
    _ _ _ _ W_all hW_proper
  have hce : (linComb μ).coeff e ≠ 0 := hμ 0
  have hQdeg : (linComb μ).natDegree = e := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      simp only [linComb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg σ hσ]; exact hk), mul_zero]
    · exact Polynomial.le_natDegree_of_ne_zero hce
  have hQne : linComb μ ≠ 0 := fun h ↦ hce (by simp [h])
  exact ⟨linComb μ, μ, rfl, hQdeg, hQne, fun j ↦ hμ j.succ⟩

/-- If `C₀, Q ∈ (E[X])[Y]` both have `Y`-degree `e`, `C₀` is nonzero over `RatFunc E`, and no
irreducible divisor of `C₀` over `RatFunc E` divides `Q`, then `resultant C₀ Q e e ≠ 0`. -/
private lemma resultant_ne_zero_of_not_dvd_factors {E : Type*} [Field E]
    (C₀ Q : (E[X])[X]) (e : ℕ)
    (hC₀_deg : C₀.natDegree = e) (hQ_deg : Q.natDegree = e)
    (hC₀_ne : C₀.map (algebraMap E[X] (RatFunc E)) ≠ 0)
    (hnot_dvd : ∀ G : (RatFunc E)[X], Irreducible G →
        G ∣ C₀.map (algebraMap E[X] (RatFunc E)) →
        ¬ (G ∣ Q.map (algebraMap E[X] (RatFunc E)))) :
    Polynomial.resultant C₀ Q e e ≠ 0 := by
  classical
  let ι : E[X] →+* RatFunc E := algebraMap E[X] (RatFunc E)
  have hcop : IsCoprime (C₀.map ι) (Q.map ι) := by
    let g := EuclideanDomain.gcd (C₀.map ι) (Q.map ι)
    have hg_ne : g ≠ 0 := fun h ↦ hC₀_ne (by
      have hd : g ∣ C₀.map ι := EuclideanDomain.gcd_dvd_left (C₀.map ι) (Q.map ι)
      rw [h, zero_dvd_iff] at hd; exact hd)
    have hg_unit : IsUnit g := by
      by_contra hnu
      obtain ⟨G, hGirr, hGdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
      exact hnot_dvd G hGirr
        (hGdvd.trans (EuclideanDomain.gcd_dvd_left _ _))
        (hGdvd.trans (EuclideanDomain.gcd_dvd_right _ _))
    obtain ⟨u, hu⟩ := hg_unit
    set ui : (RatFunc E)[X] := ↑u⁻¹
    refine ⟨ui * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι),
      ui * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (C₀.map ι) (Q.map ι)
    have hmul : ui * g = 1 := by rw [← hu]; exact u.inv_mul
    calc ui * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι) * C₀.map ι +
        ui * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι) * Q.map ι
        = ui * (C₀.map ι * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι) +
              Q.map ι * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι)) := by ring
      _ = ui * g := by rw [← hbez]
      _ = 1 := hmul
  have hC0map_deg : (C₀.map ι).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective E[X] (RatFunc E)),
      hC₀_deg]
  have hQmap_deg : (Q.map ι).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective E[X] (RatFunc E)),
      hQ_deg]
  intro h0
  have hmap0 : Polynomial.resultant (C₀.map ι) (Q.map ι)
      (C₀.map ι).natDegree (Q.map ι).natDegree = 0 := by
    rw [hC0map_deg, hQmap_deg, Polynomial.resultant_map_map, h0, map_zero]
  exact (Polynomial.resultant_eq_zero_iff.mp hmap0).2 hcop

/-- Given a primitive bivariate polynomial `Cpoly` of `Y`-degree `e ≥ 1` with `Cpoly(X, 0) ≠ 0` and
no nonconstant `X`-only factor, together with `e + 1` points `S₁'` whose `yPt` values are positive
and distinct, there exists a linear combination `Q = ∑ σ ∈ S₁', μ σ • Cσ σ` of `Y`-degree `e`
whose `Y`-resultant with `Cσ σ₀` is nonzero. -/
private lemma exists_coprime_translate_linComb {E : IntermediateField ℚ ℝ}
    (xPt yPt : ℤ × ℤ → E)
    (hyPt_pos : ∀ p : ℤ × ℤ, 0 < (yPt p : ℝ))
    (hinj_y : Function.Injective yPt)
    (Cpoly : (E[X])[X]) (hC_prim : Cpoly.IsPrimitive) (hC_ne : Cpoly ≠ 0)
    (hC_0 : Cpoly.coeff 0 ≠ 0)
    (hC_noY : ∀ p : E[X], p.map Polynomial.C ∣ Cpoly → p.natDegree = 0)
    (S₁' : Finset (ℤ × ℤ)) (hS₁'_card : S₁'.card = Cpoly.natDegree + 1)
    (σ₀ : ℤ × ℤ) (hσ₀ : σ₀ ∈ S₁') :
    ∃ (Q : (E[X])[X]) (μ : ℤ × ℤ → E),
      Q = ∑ σ ∈ S₁', Polynomial.C (Polynomial.C (μ σ)) * translateBivar (xPt σ) (yPt σ) Cpoly ∧
      Q.natDegree = Cpoly.natDegree ∧
      Polynomial.resultant (translateBivar (xPt σ₀) (yPt σ₀) Cpoly) Q
        Cpoly.natDegree Cpoly.natDegree ≠ 0 := by
  classical
  have hyPt_ne : ∀ p : ℤ × ℤ, yPt p ≠ 0 := fun p h ↦ (hyPt_pos p).ne' (by rw [h]; rfl)
  set e := Cpoly.natDegree
  set ι : E[X] →+* RatFunc E := algebraMap E[X] (RatFunc E)
  set Cσ : (ℤ × ℤ) → (E[X])[X] := fun σ ↦ translateBivar (xPt σ) (yPt σ) Cpoly
  have hCσ_prim : ∀ σ, (Cσ σ).IsPrimitive := fun σ ↦
    isPrimitive_translateBivar (hyPt_ne σ).isUnit hC_prim
  have hCσ_deg : ∀ σ, (Cσ σ).natDegree = e := fun σ ↦
    natDegree_translateBivar (hyPt_ne σ) Cpoly
  have hCmap_ne : Cpoly.map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective E[X] (RatFunc E))).mpr hC_ne
  have hCmap_deg : (Cpoly.map ι).natDegree = e :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective E[X] (RatFunc E)) Cpoly
  set facs : Multiset (RatFunc E)[X] := UniqueFactorizationMonoid.factors (Cpoly.map ι)
  have hfacs_irr : ∀ F ∈ facs, Irreducible F := fun F hF ↦
    UniqueFactorizationMonoid.irreducible_of_factor F hF
  have hfacs_prod : Associated facs.prod (Cpoly.map ι) :=
    UniqueFactorizationMonoid.factors_prod hCmap_ne
  have hfacs_deg_pos : ∀ F ∈ facs, 1 ≤ F.natDegree := fun F hF ↦ by
    have hirr := hfacs_irr F hF
    by_contra h0
    have hd0 : F.natDegree = 0 := by omega
    have hne : F ≠ 0 := hirr.ne_zero
    have hu : IsUnit F := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.isUnit_C]
      exact isUnit_iff_ne_zero.mpr fun h ↦
        hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
    exact hirr.not_isUnit hu
  have hfacs_card : facs.card ≤ e := by
    have hsum_gen : ∀ s : Multiset (RatFunc E)[X], (∀ F ∈ s, Irreducible F) →
        (s.map Polynomial.natDegree).sum = s.prod.natDegree := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
          Polynomial.natDegree_mul (hs a (Multiset.mem_cons_self _ _)).ne_zero
            (Multiset.prod_ne_zero fun h0 ↦
              (hs 0 (Multiset.mem_cons_of_mem h0)).ne_zero rfl),
          ih fun F hF ↦ hs F (Multiset.mem_cons_of_mem hF)]
    have hsum : (facs.map Polynomial.natDegree).sum = facs.prod.natDegree :=
      hsum_gen facs hfacs_irr
    have hprod_deg : facs.prod.natDegree = e := by
      obtain ⟨u, hu⟩ := hfacs_prod
      have hne : facs.prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ (hfacs_irr 0 h0).ne_zero rfl
      rw [← hCmap_deg, ← hu, Polynomial.natDegree_mul hne u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    have hge_gen : ∀ s : Multiset (RatFunc E)[X], (∀ F ∈ s, 1 ≤ F.natDegree) →
        s.card ≤ (s.map Polynomial.natDegree).sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have h1 := hs a (Multiset.mem_cons_self _ _)
        have h2 := ih fun F hF ↦ hs F (Multiset.mem_cons_of_mem hF)
        omega
    have hge_card : facs.card ≤ (facs.map Polynomial.natDegree).sum :=
      hge_gen facs hfacs_deg_pos
    omega
  have hC0map_ne : (Cσ σ₀).map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective E[X] (RatFunc E))).mpr
      (hCσ_prim σ₀).ne_zero
  set facs₀ : Multiset (RatFunc E)[X] := UniqueFactorizationMonoid.factors ((Cσ σ₀).map ι)
  have hfacs₀_irr : ∀ G ∈ facs₀, Irreducible G := fun G hG ↦
    UniqueFactorizationMonoid.irreducible_of_factor G hG
  have hnot_all_dvd : ∀ G ∈ facs₀, ∃ σ ∈ S₁', ¬ (G ∣ (Cσ σ).map ι) := by
    intro G hG
    have hGirr : Irreducible G := hfacs₀_irr G hG
    set g_raw := IsLocalization.integerNormalization (nonZeroDivisors E[X]) G
    set g := g_raw.primPart
    have hg_prim : g.IsPrimitive := g_raw.isPrimitive_primPart
    have hG_ass : Associated (g.map ι) G := by
      obtain ⟨b, hb, hspec⟩ :=
        IsLocalization.integerNormalization_spec (nonZeroDivisors E[X]) G
      change g_raw.map ι = b • G at hspec
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hιb0 : ι b ≠ 0 :=
        (map_ne_zero_iff ι (IsFractionRing.injective E[X] (RatFunc E))).mpr hb0
      have hraw : g_raw = Polynomial.C g_raw.content * g := g_raw.eq_C_content_mul_primPart
      have hbmul : b • G = Polynomial.C (ι b) * G := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E[X] (RatFunc E) (RatFunc E)[X],
          Polynomial.algebraMap_eq]
      have hraw_ne : g_raw ≠ 0 := by
        intro h0
        rw [h0, Polynomial.map_zero, hbmul] at hspec
        have hC0 : Polynomial.C (ι b) ≠ 0 := Polynomial.C_ne_zero.mpr hιb0
        exact hGirr.ne_zero ((mul_eq_zero.mp hspec.symm).resolve_left hC0)
      have hcont0 : g_raw.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hraw_ne
      have hιc0 : ι g_raw.content ≠ 0 :=
        (map_ne_zero_iff ι (IsFractionRing.injective E[X] (RatFunc E))).mpr hcont0
      have hmap_eq : Polynomial.C (ι g_raw.content) * g.map ι = Polynomial.C (ι b) * G := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hraw, hspec, hbmul]
      have hu1 : IsUnit (Polynomial.C (ι g_raw.content)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hιc0)
      have hu2 : IsUnit (Polynomial.C (ι b)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hιb0)
      refine ⟨hu1.unit * hu2.unit⁻¹, ?_⟩
      set u2inv : (RatFunc E)[X] := ↑hu2.unit⁻¹
      have hstep : g.map ι * ↑(hu1.unit * hu2.unit⁻¹) =
          (Polynomial.C (ι g_raw.content) * g.map ι) * u2inv := by
        simp only [Units.val_mul, IsUnit.unit_spec, u2inv]; ring
      have hcancel : Polynomial.C (ι b) * u2inv = 1 := by
        simp [u2inv]
      rw [hstep, hmap_eq, mul_comm (Polynomial.C (ι b)), mul_assoc, hcancel, mul_one]
    have hg_irr : Irreducible g :=
      (hg_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc E)).mpr
        (hG_ass.symm.irreducible hGirr)
    have hbad_sub : ∀ σ ∈ S₁', G ∣ (Cσ σ).map ι →
        ∃ F ∈ facs, Associated ((translateBivar (-xPt σ) (yPt σ)⁻¹ g).map ι) F := by
      intro σ _ hGdvd
      set g_back := translateBivar (-xPt σ) (yPt σ)⁻¹ g
      have hg_back_prim : g_back.IsPrimitive :=
        isPrimitive_translateBivar (inv_ne_zero (hyPt_ne σ)).isUnit hg_prim
      have hgdvd : g ∣ Cσ σ := by
        obtain ⟨q, hq⟩ := hG_ass.dvd.trans hGdvd
        have hmem : q * g.map ι ∈ Polynomial.lifts ι :=
          ⟨Cσ σ, by rw [Polynomial.coe_mapRingHom, mul_comm, ← hq]⟩
        obtain ⟨q', hq'⟩ := (hg_prim.mul_map_mem_lifts_iff (K := RatFunc E)).mp hmem
        rw [Polynomial.coe_mapRingHom] at hq'
        exact ⟨q', Polynomial.map_injective ι (IsFractionRing.injective _ _)
          (by rw [Polynomial.map_mul, hq', hq])⟩
      have hback_dvd : g_back ∣ Cpoly := by
        obtain ⟨q, hq⟩ := hgdvd
        have := congr_arg (translateBivar (-xPt σ) (yPt σ)⁻¹) hq
        rw [map_mul, translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
          translateBivar_zero_one] at this
        exact ⟨_, this⟩
      have hback_irr : Irreducible g_back := by
        refine ⟨fun hu ↦ hg_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
        · have h1 := hu.map (translateBivar (xPt σ) (yPt σ))
          rwa [translateBivar_comp, add_neg_cancel, mul_inv_cancel₀ (hyPt_ne σ),
            translateBivar_zero_one] at h1
        · have h1 := congr_arg (translateBivar (xPt σ) (yPt σ)) hab
          rw [map_mul, translateBivar_comp, add_neg_cancel, mul_inv_cancel₀ (hyPt_ne σ),
            translateBivar_zero_one] at h1
          rcases hg_irr.isUnit_or_isUnit h1 with hu | hu
          · left
            have h2 := hu.map (translateBivar (-xPt σ) (yPt σ)⁻¹)
            rwa [translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
              translateBivar_zero_one] at h2
          · right
            have h2 := hu.map (translateBivar (-xPt σ) (yPt σ)⁻¹)
            rwa [translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
              translateBivar_zero_one] at h2
      have hback_map_irr : Irreducible (g_back.map ι) :=
        (hg_back_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc E)).mp hback_irr
      have hback_map_dvd : g_back.map ι ∣ facs.prod := by
        obtain ⟨q, hq⟩ := hback_dvd
        exact dvd_trans ⟨q.map ι, by rw [hq, Polynomial.map_mul]⟩ hfacs_prod.symm.dvd
      exact UniqueFactorizationMonoid.exists_mem_factors_of_dvd hCmap_ne hback_map_irr
        (hback_map_dvd.trans hfacs_prod.dvd)
    have hstab : ∀ {σ₁ σ₂}, σ₁ ∈ S₁' → σ₂ ∈ S₁' →
        G ∣ (Cσ σ₁).map ι → G ∣ (Cσ σ₂).map ι →
        Associated ((translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g).map ι)
          ((translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g).map ι) →
        σ₁ = σ₂ := by
      intro σ₁ σ₂ _ _ _ hG2 hass_map
      set f₁ := translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g
      set f₂ := translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g
      have hf₁_prim : f₁.IsPrimitive :=
        isPrimitive_translateBivar (inv_ne_zero (hyPt_ne σ₁)).isUnit hg_prim
      have hf₂_prim : f₂.IsPrimitive :=
        isPrimitive_translateBivar (inv_ne_zero (hyPt_ne σ₂)).isUnit hg_prim
      have hass : Associated f₁ f₂ :=
        associated_of_associated_map_fractionRing hf₁_prim hf₂_prim hass_map
      have hf₁_eq : f₁ = translateBivar (xPt σ₂ - xPt σ₁) (yPt σ₂ * (yPt σ₁)⁻¹) f₂ := by
        simp only [f₁, f₂, translateBivar_comp]
        have h1 : xPt σ₂ - xPt σ₁ + -xPt σ₂ = -xPt σ₁ := by ring
        have h2 : yPt σ₂ * (yPt σ₁)⁻¹ * (yPt σ₂)⁻¹ = (yPt σ₁)⁻¹ := by
          have := hyPt_ne σ₂; field_simp
        rw [h1, h2]
      rw [hf₁_eq] at hass
      have hf₂_dvd : f₂ ∣ Cpoly := by
        obtain ⟨q, hq⟩ := hG_ass.dvd.trans hG2
        have hmem : q * g.map ι ∈ Polynomial.lifts ι :=
          ⟨Cσ σ₂, by rw [Polynomial.coe_mapRingHom, mul_comm, ← hq]⟩
        obtain ⟨q', hq'⟩ := (hg_prim.mul_map_mem_lifts_iff (K := RatFunc E)).mp hmem
        rw [Polynomial.coe_mapRingHom] at hq'
        have hgdvd : g ∣ Cσ σ₂ :=
          ⟨q', Polynomial.map_injective ι (IsFractionRing.injective _ _)
            (by rw [Polynomial.map_mul, hq', hq])⟩
        obtain ⟨r, hr⟩ := hgdvd
        have := congr_arg (translateBivar (-xPt σ₂) (yPt σ₂)⁻¹) hr
        rw [map_mul, translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ₂),
          translateBivar_zero_one] at this
        exact ⟨_, this⟩
      have hf₂_0 : f₂.coeff 0 ≠ 0 := by
        intro h0
        obtain ⟨r, hr⟩ := hf₂_dvd
        exact hC_0 (by rw [hr, Polynomial.mul_coeff_zero, h0, zero_mul])
      have hf₂_noY : ∀ p : E[X], p.map Polynomial.C ∣ f₂ → p.natDegree = 0 :=
        fun p hp ↦ hC_noY p (hp.trans hf₂_dvd)
      have hf₂_deg : 1 ≤ f₂.natDegree := by
        have hg_deg : 1 ≤ g.natDegree := by
          have h1 := hG_ass.symm.irreducible hGirr
          by_contra hlt
          have hd0 : g.natDegree = 0 := by omega
          have hmd0 : (g.map ι).natDegree = 0 := by
            rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), hd0]
          have hu : IsUnit (g.map ι) := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hmd0, Polynomial.isUnit_C]
            exact isUnit_iff_ne_zero.mpr fun h ↦
              h1.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hmd0, h, map_zero])
          exact h1.not_isUnit hu
        have hfeq : f₂.natDegree = g.natDegree :=
          natDegree_translateBivar (inv_ne_zero (hyPt_ne σ₂)) g
        omega
      have hlam_pos : 0 < ((yPt σ₂ * (yPt σ₁)⁻¹ : E) : ℝ) := by
        simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
        exact mul_pos (hyPt_pos σ₂) (inv_pos.mpr (hyPt_pos σ₁))
      have hlam_pow : ∀ d : ℕ, 1 ≤ d →
          (yPt σ₂ * (yPt σ₁)⁻¹) ^ d = 1 → yPt σ₂ * (yPt σ₁)⁻¹ = 1 := by
        intro d hd hpow
        set lam : E := yPt σ₂ * (yPt σ₁)⁻¹
        have hpow_r : (lam : ℝ) ^ d = 1 := by
          rw [← IntermediateField.coe_pow, hpow, IntermediateField.coe_one]
        rcases lt_trichotomy (lam : ℝ) 1 with hlt | heq | hgt
        · exact absurd hpow_r (pow_lt_one₀ hlam_pos.le hlt (by omega)).ne
        · exact Subtype.ext heq
        · exact absurd hpow_r (one_lt_pow₀ hgt (by omega)).ne'
      have ⟨_, hlam1⟩ :=
        translateBivar_associated_eq_of_pow_eq_one hf₂_deg hf₂_0 hf₂_noY hlam_pow hass
      have hy_eq : yPt σ₂ = yPt σ₁ := by
        have := congr_arg (· * yPt σ₁) hlam1
        simpa [inv_mul_cancel_right₀ (hyPt_ne σ₁)] using this
      exact (hinj_y hy_eq).symm
    set bad := S₁'.filter fun σ ↦ G ∣ (Cσ σ).map ι
    have hbad_le : bad.card ≤ facs.toFinset.card := by
      have hch : ∀ σ ∈ bad, ∃ F ∈ facs.toFinset,
          Associated ((translateBivar (-xPt σ) (yPt σ)⁻¹ g).map ι) F := fun σ hσ ↦ by
        obtain ⟨F, hF, hass⟩ :=
          hbad_sub σ (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hσ).2
        exact ⟨F, Multiset.mem_toFinset.mpr hF, hass⟩
      choose φ hφ_mem hφ_ass using hch
      refine Finset.card_le_card_of_injOn (fun σ ↦ if h : σ ∈ bad then φ σ h else 0) ?_ ?_
      · intro σ hσ
        have hσ' : σ ∈ bad := hσ
        dsimp only
        rw [dite_eq_left hσ']
        exact hφ_mem σ hσ'
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have hσ₁' : σ₁ ∈ bad := hσ₁
        have hσ₂' : σ₂ ∈ bad := hσ₂
        dsimp only at heq
        rw [dite_eq_left hσ₁', dite_eq_left hσ₂'] at heq
        have h2 := (hφ_ass σ₂ hσ₂').symm
        rw [← heq] at h2
        have hass12 : Associated ((translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g).map ι)
            ((translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g).map ι) :=
          (hφ_ass σ₁ hσ₁').trans h2
        exact hstab (Finset.mem_filter.mp hσ₁').1 (Finset.mem_filter.mp hσ₂').1
          (Finset.mem_filter.mp hσ₁').2 (Finset.mem_filter.mp hσ₂').2 hass12
    have hlt : bad.card < S₁'.card :=
      lt_of_le_of_lt (hbad_le.trans ((Multiset.toFinset_card_le facs).trans hfacs_card))
        (by omega)
    have hsub_bad : bad ⊆ S₁' := Finset.filter_subset _ _
    have hne : (S₁' \ bad).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_bad]; omega)
    obtain ⟨σ, hσ⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter] at hσ
    exact ⟨σ, hσ.1, fun hdvd ↦ hσ.2 ⟨hσ.1, hdvd⟩⟩
  set facList := facs₀.toFinset.toList
  have hC0_coeff_e : (Cσ σ₀).coeff e ≠ 0 := by
    rw [← hCσ_deg σ₀]
    exact Polynomial.leadingCoeff_ne_zero.mpr (hCσ_prim σ₀).ne_zero
  have hnot_list : ∀ j : Fin facList.length, ∃ σ ∈ S₁',
      ¬ (facList.get j ∣ (Cσ σ).map ι) := fun j ↦
    hnot_all_dvd (facList.get j)
      (Multiset.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem facList j)))
  obtain ⟨Q, μ, hQ_eq, hQ_deg, _hQ_ne, hQ_not_dvd⟩ := exists_linComb_avoiding_factors S₁' Cσ e σ₀
    hσ₀ (fun σ _ ↦ hCσ_deg σ) hC0_coeff_e facList hnot_list
  have hres_ne : Polynomial.resultant (Cσ σ₀) Q e e ≠ 0 :=
    resultant_ne_zero_of_not_dvd_factors (Cσ σ₀) Q e (hCσ_deg σ₀) hQ_deg hC0map_ne
      fun G hGirr hGC hGQ ↦ by
        obtain ⟨G', hG'mem, hG'ass⟩ :=
          UniqueFactorizationMonoid.exists_mem_factors_of_dvd hC0map_ne hGirr hGC
        have hG'_list : G' ∈ facList := Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr hG'mem)
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hG'_list
        exact hQ_not_dvd j (hj ▸ hG'ass.symm.dvd.trans hGQ)
  exact ⟨Q, μ, hQ_eq, hQ_deg, hres_ne⟩

/-- Propagate the lifted-triangle $X$-degree bound from `P₂ = Btilde.map C * Cpoly` to `Cpoly`. -/
private lemma liftedTri_factor_Xdeg {E : Type*} [CommRing E] [IsDomain E]
    {M q c₀ l₀ eB' dA e : ℕ} {Btilde : E[X]} {P₂ Cpoly : (E[X])[X]}
    (hBtilde_ne : Btilde ≠ 0) (hBtilde_0 : Btilde.coeff 0 ≠ 0)
    (heB' : Btilde.natDegree = eB') (hC_deg : Cpoly.natDegree ≤ e)
    (hP₂_eq : P₂ = Btilde.map Polynomial.C * Cpoly)
    (hP₂_deg : ∀ l, P₂.coeff l = 0 ∨
      ((P₂.coeff l).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + l) (2 * M - l₀ - l) : ℕ) + (c₀ : ℤ)) :
    ∀ k ≤ e, Cpoly.coeff k = 0 ∨
      ((Cpoly.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := by
  let f : ℕ → ℤ := fun k ↦ (q : ℤ) * ((l₀ + k : ℕ) : ℤ) + (c₀ : ℤ) - (dA : ℤ)
  have hf : Monotone f := by
    intro a b hab
    dsimp only [f]
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hle : ((l₀ + a : ℕ) : ℤ) ≤ ((l₀ + b : ℕ) : ℤ) := by omega
    nlinarith
  have hC_mono : ∀ k ≤ e, Cpoly.coeff k = 0 ∨ ((Cpoly.coeff k).natDegree : ℤ) ≤ f k := by
    refine coeff_natDegree_le_of_mul_map_C_of_monotone hBtilde_0 hf fun l _ ↦ ?_
    rw [← hP₂_eq]
    rcases hP₂_deg l with h0 | hdeg
    · exact Or.inl h0
    · right
      dsimp only [f]
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hmin : ((min (l₀ + l) (2 * M - l₀ - l) : ℕ) : ℤ) ≤ ((l₀ + l : ℕ) : ℤ) := by
        omega
      nlinarith
  let g : ℕ → ℤ := fun k ↦ (q : ℤ) * ((2 * M - l₀ - eB' - k : ℕ) : ℤ) + (c₀ : ℤ) - (dA : ℤ)
  have hg : Antitone g := by
    intro a b hab
    dsimp only [g]
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hle : ((2 * M - l₀ - eB' - b : ℕ) : ℤ) ≤ ((2 * M - l₀ - eB' - a : ℕ) : ℤ) := by
      omega
    nlinarith
  have hC_anti : ∀ k ≤ e, Cpoly.coeff k = 0 ∨ ((Cpoly.coeff k).natDegree : ℤ) ≤ g k := by
    refine coeff_natDegree_le_of_mul_map_C_of_antitone hBtilde_ne hC_deg hg fun k _ ↦ ?_
    rw [← hP₂_eq, heB']
    rcases hP₂_deg (k + eB') with h0 | hdeg
    · exact Or.inl h0
    · right
      dsimp only [g]
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hmin : ((min (l₀ + (k + eB')) (2 * M - l₀ - (k + eB')) : ℕ) : ℤ) ≤
          ((2 * M - l₀ - eB' - k : ℕ) : ℤ) := by omega
      nlinarith
  intro k hk
  by_cases hzk : Cpoly.coeff k = 0
  · exact Or.inl hzk
  · right
    have h1 := (hC_mono k hk).resolve_left hzk
    have h2 := (hC_anti k hk).resolve_left hzk
    dsimp only [f, g] at h1 h2
    rcases le_total (l₀ + k) (2 * M - l₀ - eB' - k) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith

/-- **Main Lifted-Triangle Zero Estimate**: no nonzero bivariate polynomial $P \in (E[X])[Y]$
supported on $\mathcal{I}(M, q, c_0)$ ($M \ge 1, q \ge 3$) can vanish at every point
$(r b_2 + s b_1, \alpha_1^r \alpha_2^s)$ for $(r, s) \in \Omega_{T_1} + \Omega_{T_2}$ once
$\lvert \Omega_{T_1} \rvert \ge 2 M + 1$,
$\lvert \Omega_{T_2} \rvert \ge 2 (q M^2 + 2 M c_0) + 1$, and both $x_z$ and $y_z$ are injective
on $\Omega_{T_1 + T_2}$. -/
theorem zero_estimate_liftedTri {E : IntermediateField ℚ ℝ}
    {M q c₀ : ℕ} (hM : 1 ≤ M) (hq : 3 ≤ q)
    {a₁ a₂ T₁ T₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {b₁ b₂ : ℤ} {α₁ α₂ : E} (hα₁ : 0 < (α₁ : ℝ)) (hα₂ : 0 < (α₂ : ℝ))
    (hcard₁ : 2 * M + 1 ≤ (latticeDiamond a₁ a₂ T₁).card)
    (hcard₂ : 2 * (q * M ^ 2 + 2 * M * c₀) + 1 ≤ (latticeDiamond a₁ a₂ T₂).card)
    (hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * b₂ + p.2 * b₁)
      (latticeDiamond a₁ a₂ (T₁ + T₂) : Set (ℤ × ℤ)))
    (hinj_y : Function.Injective (fun p : ℤ × ℤ ↦ α₁ ^ p.1 * α₂ ^ p.2))
    (P : (E[X])[X]) (hP_ne : P ≠ 0) (hP_Y : P.natDegree ≤ 2 * M)
    (hP_X : ∀ l, (P.coeff l).natDegree ≤ liftedTriDeg M q c₀ l)
    (hvanish : ∀ p ∈ latticeDiamond a₁ a₂ (T₁ + T₂),
      P.evalEval ((p.1 * b₂ + p.2 * b₁ : ℤ) : E) (α₁ ^ p.1 * α₂ ^ p.2) = 0) :
    False := by
  classical
  set xPt : ℤ × ℤ → E := fun p ↦ ((p.1 * b₂ + p.2 * b₁ : ℤ) : E)
  set yPt : ℤ × ℤ → E := fun p ↦ α₁ ^ p.1 * α₂ ^ p.2
  have hyPt_pos : ∀ p : ℤ × ℤ, 0 < (yPt p : ℝ) := fun p ↦ by
    change 0 < E.val (α₁ ^ p.1 * α₂ ^ p.2)
    rw [map_mul, map_zpow₀, map_zpow₀]
    exact mul_pos (zpow_pos hα₁ _) (zpow_pos hα₂ _)
  have hyPt_ne : ∀ p : ℤ × ℤ, yPt p ≠ 0 := fun p h ↦
    (hyPt_pos p).ne' (by rw [h]; rfl)
  have hxPt_add : ∀ p₁ p₂ : ℤ × ℤ,
      xPt (p₁.1 + p₂.1, p₁.2 + p₂.2) = xPt p₁ + xPt p₂ := fun p₁ p₂ ↦ by
    simp only [xPt]; push_cast; ring
  have hyPt_add : ∀ p₁ p₂ : ℤ × ℤ,
      yPt (p₁.1 + p₂.1, p₁.2 + p₂.2) = yPt p₁ * yPt p₂ := fun p₁ p₂ ↦ by
    simp only [yPt]
    have h1 : α₁ ≠ 0 := fun h ↦ hα₁.ne' (by rw [h]; rfl)
    have h2 : α₂ ≠ 0 := fun h ↦ hα₂.ne' (by rw [h]; rfl)
    rw [zpow_add₀ h1, zpow_add₀ h2]; ring
  have hT₁_nonneg : 0 ≤ T₁ := by
    have hne : (latticeDiamond a₁ a₂ T₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    rw [mem_latticeDiamond ha₁ ha₂] at hp
    have : 0 ≤ a₁ * |(p.1 : ℝ)| + a₂ * |(p.2 : ℝ)| := by positivity
    linarith
  have hT₂_nonneg : 0 ≤ T₂ := by
    have hne : (latticeDiamond a₁ a₂ T₂).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    rw [mem_latticeDiamond ha₁ ha₂] at hp
    have : 0 ≤ a₁ * |(p.1 : ℝ)| + a₂ * |(p.2 : ℝ)| := by positivity
    linarith
  have hsub₁ : latticeDiamond a₁ a₂ T₁ ⊆ latticeDiamond a₁ a₂ (T₁ + T₂) := fun p hp ↦ by
    rw [mem_latticeDiamond ha₁ ha₂] at hp ⊢; linarith
  have hsub₂ : latticeDiamond a₁ a₂ T₂ ⊆ latticeDiamond a₁ a₂ (T₁ + T₂) := fun p hp ↦ by
    rw [mem_latticeDiamond ha₁ ha₂] at hp ⊢; linarith
  have hinj_xE : ∀ {s : Finset (ℤ × ℤ)}, s ⊆ latticeDiamond a₁ a₂ (T₁ + T₂) →
      Set.InjOn xPt (s : Set (ℤ × ℤ)) := fun hsub p₁ hp₁ p₂ hp₂ heq ↦ by
    exact hinj_x (hsub hp₁) (hsub hp₂) (Int.cast_injective heq)
  -- Step 1: Factor out `Y^{l₀}` where `l₀ = P.natTrailingDegree`.
  set l₀ : ℕ := P.natTrailingDegree
  have hdvd_X : (Polynomial.X : (E[X])[X]) ^ l₀ ∣ P := Polynomial.X_pow_dvd_iff.mpr
    fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  obtain ⟨P₁, hP_eq₁⟩ := hdvd_X
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ hP_ne (by rw [hP_eq₁, h, mul_zero])
  have hP₁_0 : P₁.coeff 0 ≠ 0 := by
    have h : P.coeff l₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP_ne
    have hcoeff : (Polynomial.X ^ l₀ * P₁).coeff (0 + l₀) = P₁.coeff 0 :=
      Polynomial.coeff_X_pow_mul P₁ l₀ 0
    rw [zero_add] at hcoeff
    rwa [hP_eq₁, hcoeff] at h
  -- Step 2: Factor out `A(X) = P₁.content` in `(E[X])[Y]`.
  set A : E[X] := P₁.content
  set P₂ : (E[X])[X] := P₁.primPart
  have hP₁_eq₂ : P₁ = Polynomial.C A * P₂ := P₁.eq_C_content_mul_primPart
  have hA_ne : A ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₁_ne
  have hP₂_prim : P₂.IsPrimitive := P₁.isPrimitive_primPart
  have hP₂_ne : P₂ ≠ 0 := hP₂_prim.ne_zero
  -- Step 3: Swap `X ↔ Y` and factor out `\tilde{B}(Y) = (Polynomial.Bivariate.swap P₂).content`.
  set Btilde : E[X] := (Polynomial.Bivariate.swap P₂).content
  set Cpoly : (E[X])[X] := Polynomial.Bivariate.swap (Polynomial.Bivariate.swap P₂).primPart
  have hP₂_eq₃ : P₂ = Btilde.map Polynomial.C * Cpoly := by
    have hsw : Polynomial.Bivariate.swap P₂ =
        Polynomial.C Btilde * (Polynomial.Bivariate.swap P₂).primPart :=
      (Polynomial.Bivariate.swap P₂).eq_C_content_mul_primPart
    have := congr_arg Polynomial.Bivariate.swap hsw
    rw [Polynomial.Bivariate.swap_swap_apply, map_mul] at this
    have hC : Polynomial.Bivariate.swap (Polynomial.C Btilde) = Btilde.map Polynomial.C := by
      rw [← Polynomial.Bivariate.swap_map_C Btilde, Polynomial.Bivariate.swap_swap_apply]
    rwa [hC] at this
  have hBtilde_ne : Btilde ≠ 0 := by
    intro h0; exact hP₂_ne (by rw [hP₂_eq₃, h0, Polynomial.map_zero, zero_mul])
  have hC_ne : Cpoly ≠ 0 := by
    intro h0; exact hP₂_ne (by rw [hP₂_eq₃, h0, mul_zero])
  have hBtilde_0 : Btilde.coeff 0 ≠ 0 := by
    intro h0
    have hP2_0 : P₂.coeff 0 = 0 := by
      rw [hP₂_eq₃, Polynomial.mul_coeff_zero, Polynomial.coeff_map, h0, map_zero, zero_mul]
    exact hP₁_0 (by rw [hP₁_eq₂, Polynomial.coeff_C_mul, hP2_0, mul_zero])
  have hC_0 : Cpoly.coeff 0 ≠ 0 := by
    intro h0
    have hP2_0 : P₂.coeff 0 = 0 := by
      rw [hP₂_eq₃, Polynomial.mul_coeff_zero, h0, mul_zero]
    exact hP₁_0 (by rw [hP₁_eq₂, Polynomial.coeff_C_mul, hP2_0, mul_zero])
  have hC_prim : Cpoly.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hP₂_prim
    exact hP₂_prim r (hr.trans ⟨Btilde.map Polynomial.C, by rw [hP₂_eq₃, mul_comm]⟩)
  have hC_noY : ∀ g : E[X], g.map Polynomial.C ∣ Cpoly → g.natDegree = 0 := by
    intro g ⟨h, hh⟩
    have hsw_prim : (Polynomial.Bivariate.swap Cpoly).IsPrimitive := by
      have : Polynomial.Bivariate.swap Cpoly = (Polynomial.Bivariate.swap P₂).primPart :=
        Polynomial.Bivariate.swap_swap_apply _
      rw [this]; exact (Polynomial.Bivariate.swap P₂).isPrimitive_primPart
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hsw_prim
    have hdvd : Polynomial.C g ∣ Polynomial.Bivariate.swap Cpoly :=
      ⟨Polynomial.Bivariate.swap h, by rw [hh, map_mul, Polynomial.Bivariate.swap_map_C]⟩
    exact Polynomial.natDegree_eq_zero_of_isUnit (hsw_prim g hdvd)
  -- Collect exact degrees `dA = A.natDegree`, `eB' = Btilde.natDegree`, `e = Cpoly.natDegree`.
  set dA : ℕ := A.natDegree
  set eB' : ℕ := Btilde.natDegree
  set e : ℕ := Cpoly.natDegree
  have hBmap_ne : Btilde.map Polynomial.C ≠ 0 :=
    (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hBtilde_ne
  have hBmap_deg : (Btilde.map Polynomial.C).natDegree = eB' :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective Btilde
  have hsum_deg : l₀ + eB' + e ≤ 2 * M := by
    have hd1 : P.natDegree = l₀ + P₁.natDegree := by
      rw [hP_eq₁, Polynomial.natDegree_mul (pow_ne_zero l₀ Polynomial.X_ne_zero) hP₁_ne,
        Polynomial.natDegree_X_pow]
    have hd2 : P₁.natDegree = P₂.natDegree := by
      rw [hP₁_eq₂, Polynomial.natDegree_C_mul hA_ne]
    have hd3 : P₂.natDegree = eB' + e := by
      rw [hP₂_eq₃, Polynomial.natDegree_mul hBmap_ne hC_ne, hBmap_deg]
    omega
  -- Check `X`-degree bound on `P₂ = Btilde.map C * Cpoly`, then propagate to `Cpoly`.
  have hP₂_deg : ∀ l, P₂.coeff l = 0 ∨
      ((P₂.coeff l).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + l) (2 * M - l₀ - l) : ℕ) + (c₀ : ℤ) := by
    intro l
    by_cases h0 : P₂.coeff l = 0
    · exact Or.inl h0
    · right
      have hPl : P.coeff (l₀ + l) = A * P₂.coeff l := by
        rw [add_comm l₀ l, hP_eq₁, Polynomial.coeff_X_pow_mul, hP₁_eq₂, Polynomial.coeff_C_mul]
      have hdeg := hP_X (l₀ + l)
      rw [hPl, Polynomial.natDegree_mul hA_ne h0] at hdeg
      simp only [liftedTriDeg_def] at hdeg
      have : 2 * M - (l₀ + l) = 2 * M - l₀ - l := by omega
      rw [this] at hdeg
      omega
  have hC_Xdeg : ∀ k ≤ e, Cpoly.coeff k = 0 ∨
      ((Cpoly.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) :=
    liftedTri_factor_Xdeg hBtilde_ne hBtilde_0 rfl le_rfl hP₂_eq₃ hP₂_deg
  -- Check `dA ≤ q * M + c₀`.
  have hdA_le : dA ≤ q * M + c₀ := by
    have h0 := (hC_Xdeg 0 (Nat.zero_le e)).resolve_left hC_0
    have hmin : min l₀ (2 * M - l₀ - eB') ≤ M := by omega
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hmin_z : ((min (l₀ + 0) (2 * M - l₀ - eB' - 0) : ℕ) : ℤ) ≤ (M : ℤ) := by omega
    nlinarith
  -- Step 4: Split into `e = 0` (trivial) vs `e ≥ 1` (coprime translate + Sylvester resultant).
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · -- When `e = 0`, `Cpoly` is a nonzero constant, so every `z ∈ Ω_{T₂}` hits `A` or `Btilde`.
    have hC_const : Cpoly = Polynomial.C (Cpoly.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero he0
    have hC0_unit : (Cpoly.coeff 0).natDegree = 0 := by
      have h1 : Polynomial.C (Cpoly.coeff 0) ∣ Cpoly :=
        ⟨1, by rw [mul_one]; exact hC_const⟩
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hC_prim
      exact Polynomial.natDegree_eq_zero_of_isUnit (hC_prim _ h1)
    set cC : E := (Cpoly.coeff 0).coeff 0
    have hcC_ne : cC ≠ 0 := fun h ↦ hC_0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hC0_unit]
      change Polynomial.C cC = 0
      rw [h, map_zero])
    have hC_eq_CC : Cpoly = Polynomial.C (Polynomial.C cC) := by
      rw [hC_const, Polynomial.eq_C_of_natDegree_eq_zero hC0_unit]
    obtain ⟨σ₀, hσ₀⟩ :=
      Finset.card_pos.mp (by omega : 0 < (latticeDiamond a₁ a₂ T₁).card)
    set Ω₂ := latticeDiamond a₁ a₂ T₂
    have hcov : ∀ z ∈ Ω₂,
        A.eval (xPt σ₀ + xPt z) = 0 ∨ Btilde.eval (yPt σ₀ * yPt z) = 0 := by
      intro z hz
      have hv := hvanish (σ₀.1 + z.1, σ₀.2 + z.2)
        (add_mem_latticeDiamond ha₁ ha₂ hσ₀ hz)
      change P.evalEval (xPt (σ₀.1 + z.1, σ₀.2 + z.2))
        (yPt (σ₀.1 + z.1, σ₀.2 + z.2)) = 0 at hv
      rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃, hC_eq_CC] at hv
      simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
        Polynomial.evalEval_C, Polynomial.evalEval_map_C, Polynomial.eval_C] at hv
      have hynz : (yPt σ₀ * yPt z) ^ l₀ ≠ 0 :=
        pow_ne_zero l₀ (mul_ne_zero (hyPt_ne σ₀) (hyPt_ne z))
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact absurd h1 hynz
      · rcases mul_eq_zero.mp h2 with h21 | h22
        · exact Or.inl h21
        · rcases mul_eq_zero.mp h22 with h221 | h222
          · exact Or.inr h221
          · exact absurd h222 hcC_ne
    have hbadA : (Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0).card ≤ dA := by
      have hinj : Set.InjOn (fun z ↦ xPt σ₀ + xPt z)
          ((Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0) : Set (ℤ × ℤ)) :=
        fun z₁ hz₁ z₂ hz₂ h ↦ hinj_xE hsub₂
          (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 (add_left_cancel h)
      calc (Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0).card
          = ((Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0).image
              (fun z ↦ xPt σ₀ + xPt z)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ A.roots.toFinset.card := Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_image, Finset.mem_filter] at hx
              rcases hx with ⟨z, ⟨_, hrz⟩, rfl⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hA_ne]
              exact hrz
        _ ≤ A.roots.card := Multiset.toFinset_card_le _
        _ ≤ dA := Polynomial.card_roots' A
    have hbadB : (Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0).card ≤ eB' := by
      have hinj : Set.InjOn (fun z ↦ yPt σ₀ * yPt z)
          ((Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0) : Set (ℤ × ℤ)) :=
        fun z₁ _ z₂ _ h ↦ hinj_y (mul_left_cancel₀ (hyPt_ne σ₀) h)
      calc (Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0).card
          = ((Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0).image
              (fun z ↦ yPt σ₀ * yPt z)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Btilde.roots.toFinset.card := Finset.card_le_card fun y hy ↦ by
              simp only [Finset.mem_image, Finset.mem_filter] at hy
              rcases hy with ⟨z, ⟨_, hrz⟩, rfl⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hBtilde_ne]
              exact hrz
        _ ≤ Btilde.roots.card := Multiset.toFinset_card_le _
        _ ≤ eB' := Polynomial.card_roots' Btilde
    have htot : Ω₂.card ≤ dA + eB' := by
      have hsub : Ω₂ ⊆
          (Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0) ∪
            (Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0) :=
        fun z hz ↦ Finset.mem_union.mpr (by
          rcases hcov z hz with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hz, h⟩))
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (add_le_add hbadA hbadB))
    -- Contradiction: `dA + eB' ≤ (q * M + c₀) + 2 * M < 2 * (q * M^2 + 2 * M * c₀) + 1`.
    nlinarith
  · -- Main case `e ≥ 1`: pick `S₁' ⊆ Ω_{T₁}` of size `e + 1`, construct coprime `Q`.
    obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ :=
      Finset.exists_subset_card_eq (by omega : e + 1 ≤ (latticeDiamond a₁ a₂ T₁).card)
    obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁'.card)
    set ι : E[X] →+* RatFunc E := algebraMap E[X] (RatFunc E)
    set Cσ : (ℤ × ℤ) → (E[X])[X] := fun σ ↦ translateBivar (xPt σ) (yPt σ) Cpoly
    have hCσ_prim : ∀ σ, (Cσ σ).IsPrimitive := fun σ ↦
      isPrimitive_translateBivar (hyPt_ne σ).isUnit hC_prim
    have hCσ_deg : ∀ σ, (Cσ σ).natDegree = e := fun σ ↦
      natDegree_translateBivar (hyPt_ne σ) Cpoly
    have hCσ_Xdeg : ∀ σ, ∀ k ≤ e, (Cσ σ).coeff k = 0 ∨
        (((Cσ σ).coeff k).natDegree : ℤ) + (dA : ℤ) ≤
          (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := by
      intro σ k hk
      rcases hC_Xdeg k hk with hz | hdeg
      · left; simp [Cσ, hz]
      · right
        rw [natDegree_coeff_translateBivar (hyPt_ne σ) Cpoly k]
        exact hdeg
    -- Construct `Q = ∑ σ ∈ S₁', μ σ • Cσ σ` of `Y`-degree `e` with nonzero resultant with `Cσ σ₀`.
    obtain ⟨Q, μ, hQ_eq, hQ_deg, hres_ne⟩ := exists_coprime_translate_linComb xPt yPt hyPt_pos
      hinj_y Cpoly hC_prim hC_ne hC_0 hC_noY S₁' hS₁'_card σ₀ hσ₀
    -- Verify the lifted-triangle $X$-degree bound for `Q`.
    have hQ_Xdeg : ∀ k ≤ e, Q.coeff k = 0 ∨
        ((Q.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
          (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) := by
      intro k hk
      by_cases hzk : Q.coeff k = 0
      · exact Or.inl hzk
      · right
        have hsum_eq :
            Q.coeff k = ∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k := by
          rw [hQ_eq]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
          rfl
        rw [hsum_eq] at hzk ⊢
        set B : ℤ :=
          (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ) - (dA : ℤ)
        have hterm : ∀ σ ∈ S₁',
            Polynomial.C (μ σ) * (Cσ σ).coeff k = 0 ∨
              ((Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree : ℤ) ≤ B := by
          intro σ _
          rcases eq_or_ne (μ σ) 0 with hμ0 | hμ0
          · left; simp [hμ0]
          · rcases hCσ_Xdeg σ k hk with h0 | hdeg
            · left; simp [h0]
            · right
              rw [Polynomial.natDegree_C_mul hμ0]
              linarith
        have hB0 : 0 ≤ B := by
          obtain ⟨σ, hσ, hnz⟩ : ∃ σ ∈ S₁',
              Polynomial.C (μ σ) * (Cσ σ).coeff k ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hzk (Finset.sum_eq_zero hall)
          have := (hterm σ hσ).resolve_left hnz
          omega
        have hnat :
            (∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree ≤ B.toNat := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ hσ ↦ ?_)
          dsimp only [Function.comp_apply]
          rcases hterm σ hσ with hz | hle
          · rw [hz, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · omega
        omega
    -- Apply `sylvester_natDegree_le`.
    have hres_deg : (Polynomial.resultant (Cσ σ₀) Q e e).natDegree + (e + 1) * (dA + eB') ≤
        2 * (q * M ^ 2 + 2 * M * c₀) :=
      sylvester_natDegree_le hM hq he_pos hsum_deg (hCσ_Xdeg σ₀) hQ_Xdeg hres_ne
    -- Bound `badZ ⊆ Ω_{T₂}` where `A(x_σ + x_z) = 0` or `Btilde(y_σ y_z) = 0` for some `σ ∈ S₁'`.
    set badZ := (latticeDiamond a₁ a₂ T₂).filter fun z ↦
      ∃ σ ∈ S₁', A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0
    have hbadZ_card : badZ.card ≤ (e + 1) * (dA + eB') := by
      set Ω₂ := latticeDiamond a₁ a₂ T₂
      have hsub : badZ ⊆ S₁'.biUnion fun σ ↦
          (Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
            (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases hz with ⟨hz2, σ, hσ, h0⟩
        rw [Finset.mem_biUnion]
        refine ⟨σ, hσ, Finset.mem_union.mpr ?_⟩
        rcases h0 with hA0 | hB0
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz2, hA0⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hz2, hB0⟩)
      have hper : ∀ σ ∈ S₁',
          ((Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
            (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0)).card ≤ dA + eB' := by
        intro σ _
        have hbadA : (Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0).card ≤ dA := by
          have hinj : Set.InjOn (fun z ↦ xPt σ + xPt z)
              ((Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) : Set (ℤ × ℤ)) :=
            fun z₁ hz₁ z₂ hz₂ h ↦ hinj_xE hsub₂ (Finset.mem_filter.mp hz₁).1
              (Finset.mem_filter.mp hz₂).1 (add_left_cancel h)
          calc (Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0).card
              = ((Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0).image
                  (fun z ↦ xPt σ + xPt z)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ A.roots.toFinset.card := Finset.card_le_card fun x hx ↦ by
                  simp only [Finset.mem_image, Finset.mem_filter] at hx
                  rcases hx with ⟨z, ⟨_, hrz⟩, rfl⟩
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hA_ne]
                  exact hrz
            _ ≤ A.roots.card := Multiset.toFinset_card_le _
            _ ≤ dA := Polynomial.card_roots' A
        have hbadB : (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0).card ≤ eB' := by
          have hinj : Set.InjOn (fun z ↦ yPt σ * yPt z)
              ((Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0) : Set (ℤ × ℤ)) :=
            fun z₁ _ z₂ _ h ↦ hinj_y (mul_left_cancel₀ (hyPt_ne σ) h)
          calc (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0).card
              = ((Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0).image
                  (fun z ↦ yPt σ * yPt z)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ Btilde.roots.toFinset.card := Finset.card_le_card fun y hy ↦ by
                  simp only [Finset.mem_image, Finset.mem_filter] at hy
                  rcases hy with ⟨z, ⟨_, hrz⟩, rfl⟩
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hBtilde_ne]
                  exact hrz
            _ ≤ Btilde.roots.card := Multiset.toFinset_card_le _
            _ ≤ eB' := Polynomial.card_roots' Btilde
        exact (Finset.card_union_le _ _).trans (add_le_add hbadA hbadB)
      calc badZ.card
          ≤ (S₁'.biUnion fun σ ↦
              (Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
                (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ σ ∈ S₁',
              ((Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
                (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ S₁', (dA + eB') := Finset.sum_le_sum hper
        _ = (e + 1) * (dA + eB') := by rw [Finset.sum_const, hS₁'_card, smul_eq_mul]
    -- Every `z ∈ Ω_{T₂} \ badZ` is a root of `Polynomial.resultant (Cσ σ₀) Q e e`.
    obtain ⟨p_bez, q_bez, _, _, hbez_eq⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant (m := e) (n := e) (Cσ σ₀) Q
        (hCσ_deg σ₀).le hQ_deg.le (Or.inl (by omega))
    have hgood_root : ∀ z ∈ latticeDiamond a₁ a₂ T₂ \ badZ,
        (Polynomial.resultant (Cσ σ₀) Q e e).eval (xPt z) = 0 := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hCσ_zero : ∀ σ ∈ S₁', (Cσ σ).evalEval (xPt z) (yPt z) = 0 := by
        intro σ hσ
        have hnotbad : ¬ (A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0) :=
          fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨hz.1, σ, hσ, h⟩)
        have hA_nz : A.eval (xPt σ + xPt z) ≠ 0 := fun h ↦ hnotbad (Or.inl h)
        have hB_nz : Btilde.eval (yPt σ * yPt z) ≠ 0 := fun h ↦ hnotbad (Or.inr h)
        have hv := hvanish (σ.1 + z.1, σ.2 + z.2)
          (add_mem_latticeDiamond ha₁ ha₂ (hS₁'_sub hσ) hz.1)
        change P.evalEval (xPt (σ.1 + z.1, σ.2 + z.2))
          (yPt (σ.1 + z.1, σ.2 + z.2)) = 0 at hv
        rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃] at hv
        simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
          Polynomial.evalEval_C, Polynomial.evalEval_map_C] at hv
        have hynz : (yPt σ * yPt z) ^ l₀ ≠ 0 :=
          pow_ne_zero l₀ (mul_ne_zero (hyPt_ne σ) (hyPt_ne z))
        have hC_zero : Cpoly.evalEval (xPt σ + xPt z) (yPt σ * yPt z) = 0 := by
          rcases mul_eq_zero.mp hv with h1 | h2
          · exact absurd h1 hynz
          · rcases mul_eq_zero.mp h2 with h21 | h22
            · exact absurd h21 hA_nz
            · rcases mul_eq_zero.mp h22 with h221 | h222
              · exact absurd h221 hB_nz
              · exact h222
        rw [add_comm (xPt σ) (xPt z), ← evalEval_translateBivar] at hC_zero
        exact hC_zero
      have hQ_zero : Q.evalEval (xPt z) (yPt z) = 0 := by
        have heval_sum : ∀ (s : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → (E[X])[X]),
            (∑ σ ∈ s, f σ).evalEval (xPt z) (yPt z) =
              ∑ σ ∈ s, (f σ).evalEval (xPt z) (yPt z) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp only [Finset.sum_empty, Polynomial.evalEval_zero]
          | cons a s ha ih => rw [Finset.sum_cons, Polynomial.evalEval_add, Finset.sum_cons, ih]
        rw [hQ_eq, heval_sum]
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
          hCσ_zero σ hσ, mul_zero]
      have hres_eval := congr_arg (fun F ↦ F.evalEval (xPt z) (yPt z)) hbez_eq
      rw [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_mul,
        Polynomial.evalEval_C, hCσ_zero σ₀ hσ₀, hQ_zero, zero_mul, zero_mul, add_zero] at hres_eval
      exact hres_eval.symm
    -- Count `Ω_{T₂} \ badZ` via roots of `resultant (Cσ σ₀) Q e e`.
    have hgood_card : (latticeDiamond a₁ a₂ T₂ \ badZ).card ≤
        (Polynomial.resultant (Cσ σ₀) Q e e).natDegree := by
      have hinj : Set.InjOn xPt
          ((latticeDiamond a₁ a₂ T₂ \ badZ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
        fun z₁ hz₁ z₂ hz₂ h ↦
          hinj_xE hsub₂ (Finset.mem_sdiff.mp hz₁).1 (Finset.mem_sdiff.mp hz₂).1 h
      calc (latticeDiamond a₁ a₂ T₂ \ badZ).card
          = ((latticeDiamond a₁ a₂ T₂ \ badZ).image xPt).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Polynomial.resultant (Cσ σ₀) Q e e).roots.toFinset.card :=
            Finset.card_le_card fun x hx ↦ by
              simp only [Finset.mem_image] at hx
              rcases hx with ⟨z, hz, rfl⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hres_ne]
              exact hgood_root z hz
        _ ≤ (Polynomial.resultant (Cσ σ₀) Q e e).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Polynomial.resultant (Cσ σ₀) Q e e).natDegree := Polynomial.card_roots' _
    have htot_le : (latticeDiamond a₁ a₂ T₂).card ≤
        (Polynomial.resultant (Cσ σ₀) Q e e).natDegree + (e + 1) * (dA + eB') := by
      have hsplit : (latticeDiamond a₁ a₂ T₂).card =
          (latticeDiamond a₁ a₂ T₂ \ badZ).card + badZ.card :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
      omega
    omega

/-! ### Existence of Nonzero Baker-Binomial Interpolation Determinant -/

/-- Linear independence of Baker's binomial polynomials `Δ(X; k)` for `k ≤ d` over a field
of characteristic zero. -/
private lemma bakerDelta_linear_comb_eq_zero {E : Type*} [Field E] [CharZero E]
    (d : ℕ) (c : ℕ → E)
    (hsum : ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (c k) *
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ E) = 0) :
    ∀ k ≤ d, c k = 0 := by
  classical
  by_contra hne
  push Not at hne
  set S : Finset ℕ := (Finset.range (d + 1)).filter fun k ↦ c k ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hkd, hck⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hck⟩⟩
  set kmax : ℕ := S.max' hSne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
  have hkmax_le : kmax ≤ d := by
    have := (Finset.mem_filter.mp hkmax_mem).1
    rw [Finset.mem_range] at this; omega
  have hckmax : c kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).2
  have hcoeff0 := congr_arg (fun p : E[X] ↦ p.coeff kmax) hsum
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff0
  have hsingle : ∑ k ∈ Finset.range (d + 1),
      (Polynomial.C (c k) *
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ E)).coeff kmax =
      c kmax *
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax).map
          (algebraMap ℚ E)).coeff kmax := by
    rw [Finset.sum_eq_single kmax]
    · rw [Polynomial.coeff_C_mul]
    · intro k hk hk_ne
      rw [Polynomial.coeff_C_mul]
      by_cases hck : c k = 0
      · simp [hck]
      · have hk_lt : k < kmax := by
          have hle : k ≤ kmax := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk, hck⟩)
          omega
        have hdeg :
            ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ E)).natDegree =
              k := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
            TauCeti.natDegree_multichoose_X_add_one]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsingle] at hcoeff0
  have hlead_ne :
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax).map
        (algebraMap ℚ E)).coeff kmax ≠ 0 := by
    have hdeg :
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax).map
          (algebraMap ℚ E)).natDegree = kmax := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
        TauCeti.natDegree_multichoose_X_add_one]
    have hne_q : (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax) ≠ 0 :=
      Polynomial.degree_ne_bot.mp (by
        rw [TauCeti.degree_multichoose_X_add_one]; exact WithBot.coe_ne_bot)
    have hne_E : (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax).map (algebraMap ℚ E) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ E).injective).mpr hne_q
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne_E
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  exact mul_ne_zero hckmax hlead_ne hcoeff0

/-- From `N` linearly independent rows over `↥Ω`, extract `N` distinct columns in `Ω` forming an
`N × N` nonsingular submatrix. -/
private lemma exists_det_ne_zero_of_row_linearIndependent {E : Type*} [Field E]
    {α : Type*} {Ω : Finset α} {N : ℕ} (rowVec : Fin N → (↥Ω → E))
    (hli_row : LinearIndependent E rowVec) :
    ∃ pts : Fin N → ↥Ω, Function.Injective pts ∧
      (Matrix.of fun i j : Fin N ↦ rowVec i (pts j)).det ≠ 0 := by
  classical
  set A : Matrix (↥Ω) (Fin N) E := Matrix.of fun z i ↦ rowVec i z
  have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    exact funext (Fintype.linearIndependent_iff.mp hli_row c (by
      funext z
      have hz := congr_fun hc z
      change ∑ i : Fin N, rowVec i z * c i = 0 at hz
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
        (by rw [← hz]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (c i) (rowVec i z))))
  have hrankA : A.rank = N := by
    rw [← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hkerA), Module.finrank_fin_fun]
  have hrankAT : Aᵀ.rank = N := by rw [Matrix.rank_transpose, hrankA]
  have hrangeAT : LinearMap.range Aᵀ.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [Matrix.finrank_range_mulVecLin, hrankAT, Module.finrank_fin_fun])
  set r : ↥Ω → (Fin N → E) := fun z i ↦ rowVec i z
  have hspan_r : Submodule.span E (Set.range r) = ⊤ := by
    rw [← hrangeAT]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      refine ⟨Pi.single z (1 : E), ?_⟩
      funext i
      simp [A, r]
    · rintro _ ⟨w, rfl⟩
      have hvec : Aᵀ.mulVecLin w = ∑ z : ↥Ω, w z • r z := by
        funext i
        change ∑ z : ↥Ω, rowVec i z * w z = (∑ z : ↥Ω, w z • r z) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r]
        exact Finset.sum_congr rfl fun z _ ↦ mul_comm (rowVec i z) (w z)
      rw [hvec]
      exact Submodule.sum_mem _ fun z _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  obtain ⟨S, hS_sub, hspanS, hliS⟩ := exists_linearIndependent E (Set.range r)
  rw [hspan_r] at hspanS
  set T : Finset (Fin N → E) := (Finset.univ.image r).filter (· ∈ S)
  have hT_coe : (T : Set (Fin N → E)) = S := by
    ext v
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨by simpa using hS_sub hv, hv⟩⟩
  have hliT : LinearIndependent E (fun v : ↥T ↦ (v : Fin N → E)) :=
    hliS.comp (fun v : ↥T ↦ (⟨v.val, hT_coe ▸ v.property⟩ : ↥S))
      (fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : ↥S → Fin N → E) h))
  have hspanT : ⊤ ≤ Submodule.span E (Set.range (fun v : ↥T ↦ (v : Fin N → E))) := by
    rw [Subtype.range_coe_subtype]
    change ⊤ ≤ Submodule.span E (T : Set (Fin N → E))
    rw [hT_coe, hspanS]
  let bT : Module.Basis ↥T E (Fin N → E) := Module.Basis.mk hliT hspanT
  have hT_card : T.card = N := by
    have := Module.finrank_eq_card_basis bT
    rw [Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  let eT : Fin N ≃ ↥T := (T.equivFinOfCardEq hT_card).symm
  have hch : ∀ j : Fin N, ∃ z : ↥Ω, r z = (eT j).val := fun j ↦
    hS_sub (hT_coe ▸ (eT j).property)
  choose pts hpts using hch
  have hli_pts : LinearIndependent E (fun j : Fin N ↦ r (pts j)) := by
    have h1 : (fun j : Fin N ↦ r (pts j)) = (fun v : ↥T ↦ (v : Fin N → E)) ∘ eT := by
      funext j i; exact congr_fun (hpts j) i
    rw [h1]
    exact hliT.comp eT eT.injective
  have hpts_inj : Function.Injective pts := fun j₁ j₂ h ↦
    hli_pts.injective (congr_arg r h)
  refine ⟨pts, hpts_inj, ?_⟩
  set B : Matrix (Fin N) (Fin N) E := Matrix.of fun i j ↦ rowVec i (pts j)
  intro h0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv_ne
  exact funext (Fintype.linearIndependent_iff.mp hli_pts v (by
    funext i
    have hi := congr_fun hv_zero i
    change ∑ j : Fin N, rowVec i (pts j) * v j = 0 at hi
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, r] using
      (by rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (rowVec i (pts j)))))

/-- **Existence of Nonzero Interpolation Determinant**: under the hypotheses of the lifted-triangle
zero estimate, there exist $N = \lvert \mathcal{I}(M, q, c_0) \rvert$ distinct lattice points
$(r_j, s_j) \in \Omega_{T_1 + T_2}(a_1, a_2)$ at which the centered Baker-binomial interpolation
matrix
$$M_{i, j} = \Delta(r_j b_2 + s_j b_1;\, k_i)\, (\alpha_1^{r_j} \alpha_2^{s_j})^{l_i - M}$$
has nonzero determinant over $E$. -/
theorem exists_nonzero_interp_det {E : IntermediateField ℚ ℝ}
    {α₁ α₂ : E} (hα₁ : 0 < (α₁ : ℝ)) (hα₂ : 0 < (α₂ : ℝ))
    {b₁ b₂ : ℤ} {a₁ a₂ T₁ T₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {M q c₀ : ℕ} (hM : 1 ≤ M) (hq : 3 ≤ q)
    (hcard₁ : 2 * M + 1 ≤ (latticeDiamond a₁ a₂ T₁).card)
    (hcard₂ : 2 * (q * M ^ 2 + 2 * M * c₀) + 1 ≤ (latticeDiamond a₁ a₂ T₂).card)
    (hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * b₂ + p.2 * b₁)
      (latticeDiamond a₁ a₂ (T₁ + T₂) : Set (ℤ × ℤ)))
    (hinj_y : Function.Injective (fun p : ℤ × ℤ ↦ α₁ ^ p.1 * α₂ ^ p.2))
    (idx : Fin (liftedTriSet M q c₀).card ≃ ↥(liftedTriSet M q c₀)) :
    ∃ pts : Fin (liftedTriSet M q c₀).card → ℤ × ℤ,
      Function.Injective pts ∧
      (∀ j, pts j ∈ latticeDiamond a₁ a₂ (T₁ + T₂)) ∧
      (Matrix.of fun i j : Fin (liftedTriSet M q c₀).card ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (α₁ ^ (pts j).1 * α₂ ^ (pts j).2) ^
            (((idx i).val.2 : ℤ) - (M : ℤ))).det ≠ 0 := by
  classical
  let N : ℕ := (liftedTriSet M q c₀).card
  set Ω : Finset (ℤ × ℤ) := latticeDiamond a₁ a₂ (T₁ + T₂)
  set rowVec : Fin N → (↥Ω → E) := fun i z ↦
    ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
        (((z.val.1 * b₂ + z.val.2 * b₁ : ℤ) : E)) *
      (α₁ ^ z.val.1 * α₂ ^ z.val.2) ^ (idx i).val.2
  have hli_row : LinearIndependent E rowVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set P : (E[X])[X] := ∑ i : Fin N,
      Polynomial.C (Polynomial.C (c i) *
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)) *
        Polynomial.X ^ (idx i).val.2
    have hP_Y : P.natDegree ≤ 2 * M := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      dsimp only [Function.comp_apply]
      have hmem := (mem_liftedTriSet.mp (idx i).property).1
      calc (Polynomial.C (Polynomial.C (c i) *
              (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)) *
              Polynomial.X ^ (idx i).val.2).natDegree
          ≤ (Polynomial.C (Polynomial.C (c i) *
              (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map
                (algebraMap ℚ E))).natDegree +
            (Polynomial.X ^ (idx i).val.2 : (E[X])[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (idx i).val.2 :=
            add_le_add (le_of_eq (Polynomial.natDegree_C _)) (Polynomial.natDegree_X_pow_le _)
        _ ≤ 2 * M := by omega
    have hP_X : ∀ l, (P.coeff l).natDegree ≤ liftedTriDeg M q c₀ l := by
      intro l
      simp only [P, Polynomial.finsetSum_coeff]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hl
      · subst hl
        rw [mul_one]
        have hkle := (mem_liftedTriSet.mp (idx i).property).2
        calc (Polynomial.C (c i) *
                (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map
                  (algebraMap ℚ E)).natDegree
            ≤ (Polynomial.C (c i)).natDegree +
              ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map
                (algebraMap ℚ E)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + (idx i).val.1 := by
              rw [Polynomial.natDegree_C,
                Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ E).injective,
                TauCeti.natDegree_multichoose_X_add_one]
          _ ≤ liftedTriDeg M q c₀ (idx i).val.2 := by omega
      · simp
    have hvan : ∀ p ∈ Ω,
        P.evalEval ((p.1 * b₂ + p.2 * b₁ : ℤ) : E) (α₁ ^ p.1 * α₂ ^ p.2) = 0 := by
      intro p hp
      set xp : E := ((p.1 * b₂ + p.2 * b₁ : ℤ) : E)
      set yp : E := α₁ ^ p.1 * α₂ ^ p.2
      have heval_sum : ∀ (s : Finset (Fin N)) (f : Fin N → (E[X])[X]),
          (∑ i ∈ s, f i).evalEval xp yp = ∑ i ∈ s, (f i).evalEval xp yp := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty, Polynomial.evalEval_zero]
        | cons a s ha ih => rw [Finset.sum_cons, Polynomial.evalEval_add, Finset.sum_cons, ih]
      simp only [P]
      rw [heval_sum]
      have hterm : ∀ i : Fin N,
          (Polynomial.C (Polynomial.C (c i) *
            (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)) *
            Polynomial.X ^ (idx i).val.2).evalEval xp yp = c i * rowVec i ⟨p, hp⟩ := fun i ↦ by
        rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
          Polynomial.evalEval_X, Polynomial.eval_mul, Polynomial.eval_C]
        simp only [rowVec, xp, yp, mul_assoc]
      simp_rw [hterm]
      have hpt := congr_fun hc ⟨p, hp⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hpt
    have hP0 : P = 0 := by
      by_contra hPne
      exact zero_estimate_liftedTri hM hq ha₁ ha₂ hα₁ hα₂ hcard₁ hcard₂ hinj_x hinj_y
        P hPne hP_Y hP_X hvan
    intro i₀
    set l₀ := (idx i₀).val.2
    have hl₀ : l₀ ≤ 2 * M := (mem_liftedTriSet.mp (idx i₀).property).1
    have hcoeff_l : P.coeff l₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
    set cSlice : ℕ → E := fun k ↦
      if h : (k, l₀) ∈ liftedTriSet M q c₀ then c (idx.symm ⟨(k, l₀), h⟩) else 0
    have hslice_eq : P.coeff l₀ = ∑ k ∈ Finset.range (liftedTriDeg M q c₀ l₀ + 1),
        Polynomial.C (cSlice k) *
          (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ E) := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hfilter : ∑ i : Fin N,
          Polynomial.C (c i) *
            (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E) *
            (if l₀ = (idx i).val.2 then (1 : E[X]) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (idx i).val.2 = l₀),
            Polynomial.C (c i) *
              (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map
                (algebraMap ℚ E) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : (idx i).val.2 = l₀
        · simp [h]
        · have h' : l₀ ≠ (idx i).val.2 := Ne.symm h
          simp [h, h']
      rw [hfilter]
      refine Finset.sum_nbij (fun i ↦ (idx i).val.1) ?_ ?_ ?_ ?_
      · intro i hi
        have h2 : (idx i).val.2 = l₀ := (Finset.mem_filter.mp hi).2
        have h1 : (idx i).val.1 ≤ liftedTriDeg M q c₀ l₀ :=
          h2 ▸ (mem_liftedTriSet.mp (idx i).property).2
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h2₁ : (idx i₁).val.2 = l₀ := (Finset.mem_filter.mp hi₁).2
        have h2₂ : (idx i₂).val.2 = l₀ := (Finset.mem_filter.mp hi₂).2
        exact idx.injective (Subtype.ext (Prod.ext heq (h2₁.trans h2₂.symm)))
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        have hmem : (k, l₀) ∈ liftedTriSet M q c₀ :=
          mem_liftedTriSet.mpr ⟨hl₀, by dsimp only; omega⟩
        refine ⟨idx.symm ⟨(k, l₀), hmem⟩, ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        · simp
      · intro i hi
        have h2 : (idx i).val.2 = l₀ := (Finset.mem_filter.mp hi).2
        have hmem : ((idx i).val.1, l₀) ∈ liftedTriSet M q c₀ := by
          have : ((idx i).val.1, l₀) = (idx i).val := Prod.ext rfl h2.symm
          rw [this]; exact (idx i).property
        have hidx_eq : idx.symm ⟨((idx i).val.1, l₀), hmem⟩ = i := by
          apply idx.injective
          simp only [Equiv.apply_symm_apply]
          exact Subtype.ext (Prod.ext rfl h2.symm)
        simp only [cSlice, dite_eq_left hmem, hidx_eq]
    rw [hslice_eq] at hcoeff_l
    have hzero := bakerDelta_linear_comb_eq_zero (liftedTriDeg M q c₀ l₀) cSlice hcoeff_l
      (idx i₀).val.1 (mem_liftedTriSet.mp (idx i₀).property).2
    have hmem₀ : ((idx i₀).val.1, l₀) ∈ liftedTriSet M q c₀ := (idx i₀).property
    have hidx₀ : idx.symm ⟨((idx i₀).val.1, l₀), hmem₀⟩ = i₀ := by
      apply idx.injective
      simp only [Equiv.apply_symm_apply]
      exact Subtype.ext (Prod.ext rfl rfl)
    simp only [cSlice, dite_eq_left hmem₀, hidx₀] at hzero
    exact hzero
  obtain ⟨pts', hpts'_inj, hB_det⟩ := exists_det_ne_zero_of_row_linearIndependent rowVec hli_row
  refine ⟨fun j ↦ (pts' j).val, fun j₁ j₂ h ↦ hpts'_inj (Subtype.ext h),
    fun j ↦ (pts' j).property, ?_⟩
  have hα₁_ne : α₁ ≠ 0 := fun h ↦ hα₁.ne' (by simp [h])
  have hα₂_ne : α₂ ≠ 0 := fun h ↦ hα₂.ne' (by simp [h])
  set scale : Fin N → E := fun j ↦ (α₁ ^ (pts' j).val.1 * α₂ ^ (pts' j).val.2) ^ (-(M : ℤ))
  have hscale_ne : ∀ j : Fin N, scale j ≠ 0 := fun j ↦
    zpow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hα₁_ne) (zpow_ne_zero _ hα₂_ne))
  let B : Matrix (Fin N) (Fin N) E := Matrix.of fun i j ↦ rowVec i (pts' j)
  have hmat_eq : (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            ((((pts' j).val.1 * b₂ + (pts' j).val.2 * b₁ : ℤ) : E)) *
          (α₁ ^ (pts' j).val.1 * α₂ ^ (pts' j).val.2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))) =
      Matrix.of fun i j : Fin N ↦ scale j * B i j := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, B, rowVec, scale]
    set y : E := α₁ ^ (pts' j).val.1 * α₂ ^ (pts' j).val.2
    have hy : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hα₁_ne) (zpow_ne_zero _ hα₂_ne)
    have hpow : y ^ (((idx i).val.2 : ℤ) - (M : ℤ)) = y ^ (-(M : ℤ)) * y ^ (idx i).val.2 := by
      rw [← zpow_natCast y (idx i).val.2, ← zpow_add₀ hy, neg_add_eq_sub]
    rw [hpow]; ring
  dsimp only
  rw [hmat_eq, Matrix.det_mul_row scale B]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hscale_ne j) hB_det

end LaurentZero
