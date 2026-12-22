module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriWeilCurve
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveModel

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Aubry--Perret Bound for Singular Plane Curves

Proves the Aubry--Perret singular plane curve point-count bound
$$|N_F(f) - q| \le (d - 1)(d - 2)\sqrt{q} + (d - 1)$$
for every finite field $F$ of cardinality $q$ and every absolutely irreducible bivariate polynomial
$f \in F[X_0, X_1]$ of total degree $d$.

Combining the projective closure and place-center model from `PlaneCurveModel` with the Hasse--Weil
bound `TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt`, the core step is the
genus-gap inequality
$$2\left(g(K) + \sum_{a \in C} (d_a - 1)\right) \le (d - 1)(d - 2),$$
proved by passing to a large finite constant extension $K' = K \cdot k'$, selecting fractional
linear coordinates $(u, v)$ with $v \in \mathcal{L}((u)_\infty)$ and constant residues along each
place fiber $\mathcal{P}'_a$, and applying Riemann--Roch and rank--nullity to the residue map
modulo fiberwise-constant vectors.

## Main declarations

* `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_aubryPerret_of_isAbsolutelyIrreducible`.
-/

@[expose] public section

open scoped IntermediateField Polynomial

namespace MvPolynomial

universe u

/-! ### 1. Valuation bounds and fractional-linear coordinate selection -/

section GenusGapHelpers

/-- If $\varphi(x, y) = 0$ and the leading form of $\varphi$ does not vanish at $(c, 1)$, then
$v_P(y) \le \max(1, v_P(x - c y))$ at every place $P$. -/
private lemma valuation_le_max_one_valuation_sub {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) {φ : MvPolynomial (Fin 2) k} {x y : F}
    (hφxy : aeval ![x, y] φ = 0) {c : k}
    (hc : ∑ s ∈ φ.support with s 0 + s 1 = φ.totalDegree, φ.coeff s * c ^ s 0 ≠ 0) :
    P.valuation y ≤ max 1 (P.valuation (x - algebraMap k F c * y)) := by
  classical
  set v := P.valuation
  set n := φ.totalDegree
  by_contra hlt
  obtain ⟨h1, hu⟩ := max_lt_iff.mp (not_le.mp hlt)
  have hy0 : y ≠ 0 := by rintro rfl; simp at h1
  have hint : ∀ d : k, v (algebraMap k F d) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one v
  set c' := algebraMap k F c
  set w := x / y
  have hwc : v (w - c') < 1 := by
    have : w - c' = (x - c' * y) / y := by rw [sub_div, mul_div_cancel_right₀ _ hy0]
    rw [this, map_div₀, div_lt_one₀ (zero_lt_one.trans h1)]
    exact hu
  have hw : v w ≤ 1 := by
    have : w = (w - c') + c' := by ring
    rw [this]
    exact (v.map_add _ _).trans (max_le hwc.le (hint c))
  have hpow : ∀ i : ℕ, v (w ^ i - c' ^ i) < 1 := fun i ↦ by
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (⟨w, P.mem_integers_iff.mpr hw⟩ : P.integers)
      ⟨c', P.mem_integers_iff.mpr (hint c)⟩ i
    have hq' : w ^ i - c' ^ i = (w - c') * q := by simpa using congrArg Subtype.val hq
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' (P.mem_integers_iff.mp q.property)).trans_lt hwc
  have hyinv : v y⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  let t : (Fin 2 →₀ ℕ) → F := fun s ↦
    algebraMap k F (φ.coeff s) * w ^ s 0 * y⁻¹ ^ (n - (s 0 + s 1))
  let e : (Fin 2 →₀ ℕ) → F := fun s ↦
    if s 0 + s 1 = n then algebraMap k F (φ.coeff s) * c' ^ s 0 else 0
  have ht : ∑ s ∈ φ.support, t s = 0 := sum_coeff_mul_div_pow_mul_inv_pow_eq_zero hφxy hy0
  have he : ∑ s ∈ φ.support, e s =
      algebraMap k F (∑ s ∈ φ.support with s 0 + s 1 = n, φ.coeff s * c ^ s 0) := by
    rw [map_sum, Finset.sum_filter]
    simp [e, c']
  have hlt1 : v (∑ s ∈ φ.support, (t s - e s)) < 1 := by
    refine v.map_sum_lt one_ne_zero fun s hs ↦ ?_
    by_cases hsn : s 0 + s 1 = n
    · simp only [t, e, hsn, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (hint _)).trans_lt (hpow _)
    · have hpos : n - (s 0 + s 1) ≠ 0 := by
        have := add_le_totalDegree_of_mem_support hs
        omega
      simp only [t, e, hsn, ↓reduceIte, sub_zero, map_mul, map_pow]
      exact (mul_le_of_le_one_left' (mul_le_one (hint _) (pow_le_one hw _))).trans_lt
        (pow_lt_one₀ zero_le hyinv hpos)
  rw [Finset.sum_sub_distrib, ht, he, zero_sub, Valuation.map_neg,
    Valuation.IsTrivialOn.eq_one _ hc] at hlt1
  exact lt_irrefl _ hlt1

private lemma valuation_div_sub_lt_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    {Q : TauCeti.Place k F} {A B : F} {cA cB : k} (hcB : cB ≠ 0)
    (hA : Q.valuation (A - algebraMap k F cA) < 1)
    (hB : Q.valuation (B - algebraMap k F cB) < 1) :
    Q.valuation (A / B - algebraMap k F (cA / cB)) < 1 := by
  have hcB1 : Q.valuation (algebraMap k F cB) = 1 :=
    Valuation.IsTrivialOn.eq_one _ hcB
  have hB1 : Q.valuation B = 1 := by
    have hBeq : B = algebraMap k F cB + (B - algebraMap k F cB) := by ring
    rw [hBeq, Q.valuation.map_add_eq_of_lt_left (by rw [hcB1]; exact hB), hcB1]
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB1
  have hcB0 : algebraMap k F cB ≠ 0 := (map_ne_zero _).mpr hcB
  have hnum : A / B - algebraMap k F (cA / cB) =
      ((A - algebraMap k F cA) * algebraMap k F cB -
        algebraMap k F cA * (B - algebraMap k F cB)) / (B * algebraMap k F cB) := by
    rw [map_div₀]
    field_simp
    ring
  rw [hnum, map_div₀, map_mul, hB1, hcB1, mul_one, div_one]
  refine (Q.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, hcB1, mul_one]; exact hA
  · rw [map_mul]
    exact (mul_le_of_le_one_left'
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one Q.valuation cA)).trans_lt hB

/-- Over a constant-field extension $K' / k'$ with $|k'| > d + |C|$, constructs fractional-linear
coordinates $u, v \in K'$ with $u$ transcendental, $k'(u, v) = K'$, $[K' : k'(u)] \le d$,
$v \in \mathcal{L}((u)_\infty)$, and fiberwise-constant residues $(u_a, v_a) \in k' \times k'$ on
every place $Q \in \mathcal{P}'_a$. -/
private lemma exists_good_coords_of_lt_card {F K k' K' : Type*}
    [Field F] [Fintype F] [Field K] [Field k'] [Field K']
    [Algebra F K] [Algebra F k'] [Algebra F K'] [Algebra K K'] [Algebra k' K']
    [IsScalarTower F K K'] [IsScalarTower F k' K'] [Algebra.IsIntegral K K']
    (hK' : TauCeti.IsFunctionField k' K')
    {f : MvPolynomial (Fin 2) F} (hf0 : f ≠ 0)
    {x y : K} (hfxy : aeval ![x, y] f = 0)
    (hx'y'_gen : k'⟮algebraMap K K' x, algebraMap K K' y⟯ = ⊤)
    (Pset' : (Fin 3 → F) → Finset (TauCeti.Place k' K'))
    (hPset'_center : ∀ a ∈ projZeroFinset f, ∀ Q ∈ Pset' a,
      IsPlaceCenterAt x y (Q.restrict F K) a)
    (hcard_k' : ((f.totalDegree + (projZeroFinset f).card : ℕ) : ℕ∞) < ENat.card k') :
    ∃ (u₀ : K'ˣ) (v : K') (uA vA : (Fin 3 → F) → k'),
      Transcendental k' (u₀ : K') ∧
      k'⟮(u₀ : K'), v⟯ = ⊤ ∧
      Module.finrank k'⟮(u₀ : K')⟯ K' ≤ f.totalDegree ∧
      v ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.poles hK' u₀) ∧
      ∀ a ∈ projZeroFinset f, ∀ Q ∈ Pset' a,
        Q.valuation ((u₀ : K') - algebraMap k' K' (uA a)) < 1 ∧
          Q.valuation (v - algebraMap k' K' (vA a)) < 1 := by
  classical
  set d := f.totalDegree
  set C := projZeroFinset f
  set x' : K' := algebraMap K K' x
  set y' : K' := algebraMap K K' y
  set f' : MvPolynomial (Fin 2) k' := f.map (algebraMap F k')
  have hf'0 : f' ≠ 0 := by
    intro h0
    exact hf0 (MvPolynomial.map_injective (algebraMap F k') (algebraMap F k').injective
      (h0.trans (map_zero _).symm))
  have hf'_deg : f'.totalDegree = d :=
    totalDegree_map_eq_of_injective (algebraMap F k').injective f
  have hf'xy : aeval ![x', y'] f' = 0 := by
    rw [aeval_map_algebraMap]
    have hcomp_eval : (aeval ![x', y'] : MvPolynomial (Fin 2) F →ₐ[F] K') =
        (IsScalarTower.toAlgHom F K K').comp (aeval ![x, y]) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [x', y']
    change (aeval ![x', y'] : MvPolynomial (Fin 2) F →ₐ[F] K') f = 0
    rw [hcomp_eval, AlgHom.comp_apply, hfxy, map_zero]
  have hcard_d : (f'.totalDegree : ℕ∞) < ENat.card k' := by
    rw [hf'_deg]
    exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right d C.card) hcard_k'
  obtain ⟨γ, hγ⟩ := exists_sum_coeff_mul_pow_ne_zero hf'0 hcard_d
  set w : K' := x' - algebraMap k' K' γ * y' with hw_def
  have hx'_eq : x' = w + algebraMap k' K' γ * y' := by rw [hw_def]; ring
  have hpair_ne : ∀ a ∈ C,
      algebraMap F k' (a 2) ≠ 0 ∨
        algebraMap F k' (a 0) - γ * algebraMap F k' (a 1) ≠ 0 := by
    intro a ha
    have hnorm : IsNormalizedProj a := by
      simp only [C, mem_projZeroFinset] at ha
      exact ha.1
    have ha0 : homEval f a = 0 := by
      simp only [C, mem_projZeroFinset] at ha
      exact ha.2
    rcases hnorm with h2 | ⟨h2, h1⟩ | ⟨h2, h1, h0⟩
    · exact Or.inl (by rw [h2, map_one]; exact one_ne_zero)
    · right
      intro hsub
      rw [h1, map_one, mul_one, sub_eq_zero] at hsub
      have ha_eq : (fun i ↦ algebraMap F k' (a i)) = ![γ, 1, 0] := by
        ext i; fin_cases i <;> simp [hsub, h1, h2]
      have hhom0 : homEvalDeg d f' ![γ, 1, 0] = 0 := by
        rw [← ha_eq, homEvalDeg_map, show homEvalDeg d f a = homEval f a from rfl, ha0, map_zero]
      rw [homEvalDeg_inf_one (by rw [hf'_deg]) γ] at hhom0
      exact hγ (by simpa [hf'_deg] using hhom0)
    · right
      rw [h0, h1, map_one, map_zero, mul_zero, sub_zero]
      exact one_ne_zero
  set badT : Finset k' := C.image fun a ↦
    -(algebraMap F k' (a 2)) / (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1))
  have hcard_badT : (badT.card : ℕ∞) < ENat.card k' := by
    have hle : badT.card ≤ C.card := Finset.card_image_le
    exact lt_of_le_of_lt (by exact_mod_cast hle.trans (Nat.le_add_left C.card d)) hcard_k'
  have hex_t : ∃ t : k', t ∉ badT := by
    by_contra hall
    push Not at hall
    have huniv : (badT : Set k') = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hcard_eq : (badT.card : ℕ∞) = ENat.card k' := by
      rw [← Set.encard_coe_eq_coe_finsetCard, huniv, Set.encard_univ]
    exact lt_irrefl _ (hcard_eq ▸ hcard_badT)
  obtain ⟨t, ht_notMem⟩ := hex_t
  have hdenom_ne : ∀ a ∈ C,
      algebraMap F k' (a 2) + t * (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1)) ≠ 0 := by
    intro a ha h0
    rcases hpair_ne a ha with ha2 | hdiff
    · by_cases hdiff0 : algebraMap F k' (a 0) - γ * algebraMap F k' (a 1) = 0
      · rw [hdiff0, mul_zero, add_zero] at h0; exact ha2 h0
      · apply ht_notMem
        refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
        exact eq_div_of_mul_eq hdiff0 (by linear_combination h0) |>.symm
    · apply ht_notMem
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      exact eq_div_of_mul_eq hdiff (by linear_combination h0) |>.symm
  have hval_w : ∀ Q : TauCeti.Place k' K', Q.valuation y' ≤ max 1 (Q.valuation w) := fun Q ↦
    valuation_le_max_one_valuation_sub Q hf'xy hγ
  have hwy'_gen : k'⟮w, y'⟯ = ⊤ := by
    have hw' : w ∈ k'⟮w, y'⟯ := IntermediateField.mem_adjoin_pair_left k' w y'
    have hy'' : y' ∈ k'⟮w, y'⟯ := IntermediateField.mem_adjoin_pair_right k' w y'
    refine top_le_iff.mp (hx'y'_gen ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    rintro z (rfl | rfl)
    · rw [hx'_eq]; exact add_mem hw' (mul_mem (IntermediateField.algebraMap_mem _ γ) hy'')
    · exact hy''
  have hw_tr : Transcendental k' w := by
    intro hwalg
    have hyc : y' ∈ algebraicClosure k' K' :=
      (TauCeti.Place.mem_algebraicClosure_iff_forall_mem_integers hK').mpr fun Q ↦
        Q.mem_integers_iff.mpr <| (hval_w Q).trans
          (max_le le_rfl (Q.mem_integers_iff.mp (Q.mem_integers_of_mem_algebraicClosure
            (mem_algebraicClosure_iff.mpr hwalg))))
    have hxc : x' ∈ algebraicClosure k' K' :=
      hx'_eq ▸ add_mem (mem_algebraicClosure_iff.mpr hwalg)
        (mul_mem (IntermediateField.algebraMap_mem _ γ) hyc)
    obtain ⟨z, hz⟩ := hK'.exists_transcendental
    have hle : k'⟮x', y'⟯ ≤ algebraicClosure k' K' :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ (rfl | rfl) <;> assumption)
    exact hz (mem_algebraicClosure_iff.mp (hle (hx'y'_gen ▸ IntermediateField.mem_top)))
  have hw0 : w ≠ 0 := fun h ↦ hw_tr (h ▸ isAlgebraic_zero)
  set lam : K' := 1 + algebraMap k' K' t * w
  have hlam0 : lam ≠ 0 := by
    intro h0
    have ht0 : t ≠ 0 := by rintro rfl; simp [lam] at h0
    have hweq : w = algebraMap k' K' (-t⁻¹) := by
      rw [map_neg, map_inv₀]
      have h1 : algebraMap k' K' t * w = -1 := by linear_combination h0
      have htK : algebraMap k' K' t ≠ 0 := (map_ne_zero _).mpr ht0
      calc w = (algebraMap k' K' t)⁻¹ * (algebraMap k' K' t * w) := by field_simp
        _ = -(algebraMap k' K' t)⁻¹ := by rw [h1]; ring
    exact hw_tr (hweq ▸ isAlgebraic_algebraMap (-t⁻¹))
  set u : K' := w / lam
  set v : K' := y' / lam
  have hu0 : u ≠ 0 := div_ne_zero hw0 hlam0
  set u₀ : K'ˣ := Units.mk0 u hu0
  have h1_sub : 1 - algebraMap k' K' t * u = lam⁻¹ := by
    have hlam0' : 1 + algebraMap k' K' t * w ≠ 0 := hlam0
    dsimp only [u, lam]
    field_simp [hlam0']
    ring
  have hw_of_u : w = u / (1 - algebraMap k' K' t * u) := by
    rw [h1_sub, div_inv_eq_mul]
    dsimp only [u]
    exact (div_mul_cancel₀ w hlam0).symm
  have hku_eq_kw : k'⟮u⟯ = k'⟮w⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact div_mem (IntermediateField.mem_adjoin_simple_self k' w)
        (add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ t)
          (IntermediateField.mem_adjoin_simple_self k' w)))
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      rw [hw_of_u]
      exact div_mem (IntermediateField.mem_adjoin_simple_self k' u)
        (sub_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ t)
          (IntermediateField.mem_adjoin_simple_self k' u)))
  have hu_tr : Transcendental k' u := by
    intro hualg
    have _ : FiniteDimensional k' k'⟮u⟯ :=
      IntermediateField.adjoin.finiteDimensional hualg.isIntegral
    have hw_mem : w ∈ k'⟮u⟯ := hku_eq_kw ▸ IntermediateField.mem_adjoin_simple_self k' w
    exact hw_tr
      (((Algebra.IsIntegral.isIntegral (R := k') (⟨w, hw_mem⟩ : k'⟮u⟯)).map
        (IntermediateField.val k'⟮u⟯)).isAlgebraic)
  have huv_gen : k'⟮u, v⟯ = ⊤ := by
    have hu' : u ∈ k'⟮u, v⟯ := IntermediateField.mem_adjoin_pair_left k' u v
    have hv' : v ∈ k'⟮u, v⟯ := IntermediateField.mem_adjoin_pair_right k' u v
    have hw' : w ∈ k'⟮u, v⟯ := by
      rw [hw_of_u]
      exact div_mem hu' (sub_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ t) hu'))
    have hlam' : lam ∈ k'⟮u, v⟯ :=
      add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ t) hw')
    have hy'' : y' ∈ k'⟮u, v⟯ := by
      have : y' = v * lam := (div_mul_cancel₀ y' hlam0).symm
      rw [this]; exact mul_mem hv' hlam'
    refine top_le_iff.mp (hwy'_gen ▸ IntermediateField.adjoin_le_iff.mpr ?_)
    rintro z (rfl | rfl)
    · exact hw'
    · exact hy''
  have hval_u : ∀ Q : TauCeti.Place k' K', Q.valuation v ≤ max 1 (Q.valuation u) := by
    intro Q
    have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤ max (Q.valuation lam) (Q.valuation w) := by
      have h1eq : (1 : K') = lam - algebraMap k' K' t * w := by dsimp only [lam]; ring
      calc (1 : WithZero (Multiplicative ℤ)) = Q.valuation (1 : K') := (map_one _).symm
        _ = Q.valuation (lam - algebraMap k' K' t * w) := by rw [← h1eq]
        _ ≤ max (Q.valuation lam) (Q.valuation (algebraMap k' K' t * w)) :=
            Q.valuation.map_sub _ _
        _ ≤ max (Q.valuation lam) (Q.valuation w) := by
          refine max_le_max le_rfl ?_
          rw [map_mul]
          exact mul_le_of_le_one_left'
            (Valuation.IsTrivialOn.valuation_algebraMap_le_one Q.valuation t)
    have hy'_le : Q.valuation y' ≤ max (Q.valuation lam) (Q.valuation w) :=
      (hval_w Q).trans (max_le h1_le le_sup_right)
    have hlam_pos : (0 : WithZero (Multiplicative ℤ)) < Q.valuation lam :=
      pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hlam0)
    rw [show v = y' / lam from rfl, show u = w / lam from rfl, map_div₀, map_div₀]
    rcases le_total (Q.valuation lam) (Q.valuation w) with hlw | hwl
    · rw [max_eq_right hlw] at hy'_le
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine le_trans ?_ le_sup_right
      gcongr
    · rw [max_eq_left hwl] at hy'_le
      exact ((div_le_one₀ hlam_pos).mpr hy'_le).trans le_sup_left
  have hv_mem_poles : v ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.poles hK' u₀) :=
    TauCeti.mem_riemannRochSpace_iff.mpr fun Q ↦ by
      rw [TauCeti.Divisor.coeff_poles, Units.val_mk0]
      refine (hval_u Q).trans (max_le ?_ ?_)
      · rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr le_sup_right
      · rw [Q.valuation_eq_exp_neg_ord hu0]; exact WithZero.exp_le_exp.mpr le_sup_left
  have _ : FiniteDimensional k'⟮u⟯ K' := hK'.finiteDimensional_adjoin hu_tr
  have _ : FiniteDimensional k'⟮w⟯ K' := hK'.finiteDimensional_adjoin hw_tr
  have hm_le_d : Module.finrank k'⟮u⟯ K' ≤ d := by
    have hm_eq_w : Module.finrank k'⟮u⟯ K' = Module.finrank k'⟮w⟯ K' := by
      have aux : ∀ L₁ L₂ : IntermediateField k' K', L₁ = L₂ →
          Module.finrank L₁ K' = Module.finrank L₂ K' := by rintro L _ rfl; rfl
      exact aux k'⟮u⟯ k'⟮w⟯ hku_eq_kw
    rw [hm_eq_w, ← (Field.primitive_element_iff_minpoly_natDegree_eq k'⟮w⟯ y').mp <|
      IntermediateField.restrictScalars_injective k' <| by
        rw [IntermediateField.adjoin_simple_adjoin_simple, hwy'_gen,
          IntermediateField.restrictScalars_top], ← hf'_deg]
    refine natDegree_minpoly_le_totalDegree (u := IntermediateField.AdjoinSimple.gen k' w) ?_ hγ
    rw [IntermediateField.AdjoinSimple.algebraMap_gen, ← hx'_eq]
    exact hf'xy
  let denomA : (Fin 3 → F) → k' := fun a ↦
    algebraMap F k' (a 2) + t * (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1))
  let uA : (Fin 3 → F) → k' := fun a ↦
    (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1)) / denomA a
  let vA : (Fin 3 → F) → k' := fun a ↦ algebraMap F k' (a 1) / denomA a
  refine ⟨u₀, v, uA, vA, hu_tr, huv_gen, hm_le_d, hv_mem_poles, fun a ha Q hQ ↦ ?_⟩
  have hPcenter : IsPlaceCenterAt x y (Q.restrict F K) a := hPset'_center a ha Q hQ
  have hden0 : denomA a ≠ 0 := hdenom_ne a ha
  have he_pos : 0 < TauCeti.Place.ramificationIdx K Q := TauCeti.Place.ramificationIdx_pos K Q
  have hlift_lt : ∀ z : K, (Q.restrict F K).valuation z < 1 →
      Q.valuation (algebraMap K K' z) < 1 := fun z hz ↦ by
    rw [TauCeti.Place.valuation_algebraMap_restrict F K Q z]
    exact pow_lt_one₀ zero_le hz he_pos.ne'
  have hlift_gt : ∀ z : K, 1 < (Q.restrict F K).valuation z →
      1 < Q.valuation (algebraMap K K' z) := fun z hz ↦ by
    rw [TauCeti.Place.valuation_algebraMap_restrict F K Q z]
    exact one_lt_pow₀ hz he_pos.ne'
  have halg_eq : ∀ c : F, algebraMap K K' (algebraMap F K c) =
      algebraMap k' K' (algebraMap F k' c) := fun c ↦ by
    rw [← IsScalarTower.algebraMap_apply F K K', ← IsScalarTower.algebraMap_apply F k' K']
  have hint_k' : ∀ c : k', Q.valuation (algebraMap k' K' c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one Q.valuation
  rcases hPcenter with ⟨h2, hx, hy⟩ | ⟨h2, h1, hy, hxy⟩ | ⟨h2, h1, h0, hx, hyx⟩
  · have hx' : Q.valuation (x' - algebraMap k' K' (algebraMap F k' (a 0))) < 1 := by
      simpa only [map_sub, halg_eq] using hlift_lt _ hx
    have hy' : Q.valuation (y' - algebraMap k' K' (algebraMap F k' (a 1))) < 1 := by
      simpa only [map_sub, halg_eq] using hlift_lt _ hy
    have hw' : Q.valuation (w - algebraMap k' K' (algebraMap F k' (a 0) -
        γ * algebraMap F k' (a 1))) < 1 := by
      have hweq : w - algebraMap k' K' (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1)) =
          (x' - algebraMap k' K' (algebraMap F k' (a 0))) -
            algebraMap k' K' γ * (y' - algebraMap k' K' (algebraMap F k' (a 1))) := by
        simp only [w, map_sub, map_mul]; ring
      rw [hweq]
      exact (Q.valuation.map_sub _ _).trans_lt (max_lt hx'
        (by rw [map_mul]; exact (mul_le_of_le_one_left' (hint_k' γ)).trans_lt hy'))
    have hlam' : Q.valuation (lam - algebraMap k' K' (denomA a)) < 1 := by
      have hleq : lam - algebraMap k' K' (denomA a) =
          algebraMap k' K' t * (w - algebraMap k' K'
            (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1))) := by
        simp only [lam, denomA, h2, map_add, map_mul, map_one, map_sub]; ring
      rw [hleq, map_mul]
      exact (mul_le_of_le_one_left' (hint_k' t)).trans_lt hw'
    exact ⟨valuation_div_sub_lt_one hden0 hw' hlam', valuation_div_sub_lt_one hden0 hy' hlam'⟩
  · have hy'_gt : 1 < Q.valuation y' := hlift_gt y hy
    have hy'0 : y' ≠ 0 := by
      intro h; rw [h, map_zero] at hy'_gt; exact not_lt_of_ge zero_le hy'_gt
    have hy'inv : Q.valuation y'⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy'_gt
    have hxy' : Q.valuation (x' / y' - algebraMap k' K' (algebraMap F k' (a 0))) < 1 := by
      simpa only [map_sub, map_div₀, halg_eq] using hlift_lt _ hxy
    have hw' : Q.valuation (w / y' - algebraMap k' K' (algebraMap F k' (a 0) -
        γ * algebraMap F k' (a 1))) < 1 := by
      have hweq : w / y' - algebraMap k' K' (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1)) =
          x' / y' - algebraMap k' K' (algebraMap F k' (a 0)) := by
        simp only [w, h1, map_one, mul_one, map_sub]
        field_simp [hy'0]
        ring
      rw [hweq]; exact hxy'
    have hlam' : Q.valuation (lam / y' - algebraMap k' K' (denomA a)) < 1 := by
      have hleq : lam / y' - algebraMap k' K' (denomA a) =
          y'⁻¹ + algebraMap k' K' t *
            (w / y' - algebraMap k' K' (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1))) := by
        simp only [lam, denomA, h2, map_zero, zero_add, map_mul]
        field_simp [hy'0]
        ring
      rw [hleq]
      exact (Q.valuation.map_add _ _).trans_lt (max_lt hy'inv
        (by rw [map_mul]; exact (mul_le_of_le_one_left' (hint_k' t)).trans_lt hw'))
    have hu_eq : (u₀ : K') = (w / y') / (lam / y') := by
      change w / lam = _; rw [div_div_div_cancel_right₀ hy'0]
    have hv_eq : v = (1 : K') / (lam / y') := by
      dsimp only [v]; field_simp [hy'0, hlam0]
    have h1_lt : Q.valuation ((1 : K') - algebraMap k' K' (algebraMap F k' (a 1))) < 1 := by
      simp [h1]
    exact ⟨hu_eq ▸ valuation_div_sub_lt_one hden0 hw' hlam',
      hv_eq ▸ valuation_div_sub_lt_one hden0 h1_lt hlam'⟩
  · have hx'_gt : 1 < Q.valuation x' := hlift_gt x hx
    have hx'0 : x' ≠ 0 := by
      intro h; rw [h, map_zero] at hx'_gt; exact not_lt_of_ge zero_le hx'_gt
    have hx'inv : Q.valuation x'⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx'_gt
    have hyx' : Q.valuation (y' / x') < 1 := by
      simpa only [map_div₀] using hlift_lt _ hyx
    have hw' : Q.valuation (w / x' - algebraMap k' K' (algebraMap F k' (a 0) -
        γ * algebraMap F k' (a 1))) < 1 := by
      have hweq : w / x' - algebraMap k' K' (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1)) =
          -(algebraMap k' K' γ * (y' / x')) := by
        simp only [w, h0, h1, map_one, map_zero, mul_zero, sub_zero]
        field_simp [hx'0]
        ring
      rw [hweq, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_left' (hint_k' γ)).trans_lt hyx'
    have hlam' : Q.valuation (lam / x' - algebraMap k' K' (denomA a)) < 1 := by
      have hleq : lam / x' - algebraMap k' K' (denomA a) =
          x'⁻¹ + algebraMap k' K' t *
            (w / x' - algebraMap k' K' (algebraMap F k' (a 0) - γ * algebraMap F k' (a 1))) := by
        simp only [lam, denomA, h2, map_zero, zero_add, map_mul]
        field_simp [hx'0]
        ring
      rw [hleq]
      exact (Q.valuation.map_add _ _).trans_lt (max_lt hx'inv
        (by rw [map_mul]; exact (mul_le_of_le_one_left' (hint_k' t)).trans_lt hw'))
    have hu_eq : (u₀ : K') = (w / x') / (lam / x') := by
      change w / lam = _; rw [div_div_div_cancel_right₀ hx'0]
    have hv_eq : v = (y' / x') / (lam / x') := by
      dsimp only [v]; rw [div_div_div_cancel_right₀ hx'0]
    have hyx_sub : Q.valuation (y' / x' - algebraMap k' K' (algebraMap F k' (a 1))) < 1 := by
      simpa [h1] using hyx'
    exact ⟨hu_eq ▸ valuation_div_sub_lt_one hden0 hw' hlam',
      hv_eq ▸ valuation_div_sub_lt_one hden0 hyx_sub hlam'⟩

/-- Riemann--Roch and rank--nullity section count in $K' / k'$ given fractional-linear coordinates
$(u_0, v)$ with fiberwise-constant residues on pairwise-disjoint place fibers $\mathcal{P}'_a$. -/
private lemma two_mul_genus_add_delta_le_of_good_coords {ι k' K' : Type*}
    [Field k'] [Field K'] [Algebra k' K']
    (hK' : TauCeti.IsFunctionField k' K') (hex' : IsIntegrallyClosedIn k' K')
    {d : ℕ} (hd2 : 2 ≤ d) (C : Finset ι)
    (Pset' : ι → Finset (TauCeti.Place k' K'))
    (hPset'_disj : Set.PairwiseDisjoint (C : Set ι) Pset')
    (hda_ge1 : ∀ a ∈ C, 1 ≤ ∑ Q ∈ Pset' a, Q.degree)
    (u₀ : K'ˣ) (v : K') (uA vA : ι → k')
    (hu_tr : Transcendental k' (u₀ : K'))
    (huv_gen : k'⟮(u₀ : K'), v⟯ = ⊤)
    (hm_le_d : Module.finrank k'⟮(u₀ : K')⟯ K' ≤ d)
    (hv_mem_poles : v ∈ TauCeti.riemannRochSpace (TauCeti.Divisor.poles hK' u₀))
    (hres_uv : ∀ a ∈ C, ∀ Q ∈ Pset' a,
      Q.valuation ((u₀ : K') - algebraMap k' K' (uA a)) < 1 ∧
        Q.valuation (v - algebraMap k' K' (vA a)) < 1) :
    2 * (TauCeti.genus k' K' + ∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1)) ≤
      (d - 1) * (d - 2) := by
  classical
  set u : K' := (u₀ : K')
  have _ : FiniteDimensional k'⟮u⟯ K' := hK'.finiteDimensional_adjoin hu_tr
  set m : ℕ := Module.finrank k'⟮u⟯ K'
  have hm_ge1 : 1 ≤ m := Module.finrank_pos
  set S : Finset (TauCeti.Place k' K') := C.biUnion Pset'
  set E : TauCeti.Divisor k' K' := TauCeti.AlgebraicGeometry.WeilDivisor.ofFinset S
  have hdegE : TauCeti.Divisor.degree E = ∑ Q ∈ S, (Q.degree : ℤ) := by
    rw [TauCeti.Divisor.degree_eq_weightedDegree,
      TauCeti.AlgebraicGeometry.WeilDivisor.weightedDegree_ofFinset]
  have hsumS_deg : ∑ Q ∈ S, Q.degree = ∑ a ∈ C, ∑ Q ∈ Pset' a, Q.degree :=
    Finset.sum_biUnion hPset'_disj
  have hpoles_zero : ∀ Q ∈ S,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff (TauCeti.Divisor.poles hK' u₀) Q = 0 := by
    intro Q hQ
    obtain ⟨a, ha, hQa⟩ := Finset.mem_biUnion.mp hQ
    have hu_le : Q.valuation u ≤ 1 := valuation_sub_lt_one_imp_le_one (hres_uv a ha Q hQa).1
    exact (TauCeti.Divisor.coeff_poles_eq_zero_iff hK' u₀ Q).mpr (Q.mem_integers_iff.mpr hu_le)
  obtain ⟨c₀, hc₀⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hK' hex'
  set r : ℕ := max m (c₀ + TauCeti.Divisor.degree E).toNat
  set D : TauCeti.Divisor k' K' := (r : ℤ) • TauCeti.Divisor.poles hK' u₀
  have hdegD : TauCeti.Divisor.degree D = (r : ℤ) * (m : ℤ) := by
    rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_poles hK' u₀ hu_tr]
  have hD_coeff_S : ∀ Q ∈ S,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff D Q = 0 := fun Q hQ ↦ by
    simp [D, hpoles_zero Q hQ]
  have hdegE_nonneg : 0 ≤ TauCeti.Divisor.degree E := by
    rw [hdegE]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hRR_D : TauCeti.Divisor.dim D = TauCeti.Divisor.degree D + 1 - TauCeti.genus k' K' := by
    refine hc₀ D ?_
    rw [hdegD]
    have hr_ge : c₀ + TauCeti.Divisor.degree E ≤ (r : ℤ) :=
      (Int.self_le_toNat _).trans (by exact_mod_cast le_max_right m _)
    have hm_int : (1 : ℤ) ≤ m := by exact_mod_cast hm_ge1
    nlinarith
  have hRR_DE : TauCeti.Divisor.dim (D - E) =
      TauCeti.Divisor.degree (D - E) + 1 - TauCeti.genus k' K' := by
    refine hc₀ (D - E) ?_
    rw [TauCeti.Divisor.degree_sub, hdegD]
    have hr_ge : c₀ + TauCeti.Divisor.degree E ≤ (r : ℤ) :=
      (Int.self_le_toNat _).trans (by exact_mod_cast le_max_right m _)
    have hm_int : (1 : ℤ) ≤ m := by exact_mod_cast hm_ge1
    nlinarith
  have _ : FiniteDimensional k' (TauCeti.riemannRochSpace D) :=
    TauCeti.finiteDimensional_riemannRochSpace hK' D
  have _ : FiniteDimensional k' (TauCeti.riemannRochSpace (D - E)) :=
    TauCeti.finiteDimensional_riemannRochSpace hK' (D - E)
  have _ : ∀ Q : S, FiniteDimensional k' Q.val.ResidueField := fun Q ↦
    Q.val.finiteDimensional_residueField hK'
  have hz_int : ∀ (z : TauCeti.riemannRochSpace D) (Q : S), z.val ∈ Q.val.integers := by
    intro z Q
    rw [Q.val.mem_integers_iff]
    have hmem := (TauCeti.mem_riemannRochSpace_iff.mp z.property) Q.val
    simpa [hD_coeff_S Q.val Q.property] using hmem
  let ev : TauCeti.riemannRochSpace D →ₗ[k'] (∀ Q : S, Q.val.ResidueField) :=
    { toFun := fun z Q ↦ IsLocalRing.residue Q.val.integers ⟨z.val, hz_int z Q⟩
      map_add' := fun z₁ z₂ ↦ by
        ext Q; exact map_add (IsLocalRing.residue Q.val.integers) ⟨z₁.val, _⟩ ⟨z₂.val, _⟩
      map_smul' := fun c z ↦ by
        ext Q
        have hsmul : (⟨(c • z).val, hz_int (c • z) Q⟩ : Q.val.integers) =
            algebraMap k' Q.val.integers c * ⟨z.val, hz_int z Q⟩ := by
          apply Subtype.ext
          simp [Algebra.smul_def, TauCeti.Place.coe_algebraMap_constants]
        change IsLocalRing.residue Q.val.integers ⟨(c • z).val, hz_int (c • z) Q⟩ =
          c • IsLocalRing.residue Q.val.integers ⟨z.val, hz_int z Q⟩
        rw [hsmul, map_mul, ← Q.val.algebraMap_residueField, Algebra.smul_def] }
  have hker_ev_iff : ∀ z : TauCeti.riemannRochSpace D,
      z ∈ LinearMap.ker ev ↔ z.val ∈ TauCeti.riemannRochSpace (D - E) := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro hker_z
      rcases eq_or_ne z.val 0 with hz0 | hz0
      · rw [hz0]; exact zero_mem _
      · rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hz0]
        intro Q
        have hDord : -(TauCeti.AlgebraicGeometry.WeilDivisor.coeff D Q) ≤ Q.ord z.val :=
          (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hz0).mp z.property Q
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofFinset S Q]
        split_ifs with hQS
        · rw [hD_coeff_S Q hQS]
          have hres0 : IsLocalRing.residue Q.integers ⟨z.val, hz_int z ⟨Q, hQS⟩⟩ = 0 :=
            congrFun hker_z ⟨Q, hQS⟩
          have hord_pos : 0 < Q.ord z.val := (Q.residue_eq_zero_iff_ord_pos hz0).mp hres0
          omega
        · omega
    · intro hzDE
      ext Q
      rcases eq_or_ne z.val 0 with hz0 | hz0
      · have hzero : (⟨z.val, hz_int z Q⟩ : Q.val.integers) = 0 := Subtype.ext hz0
        change IsLocalRing.residue Q.val.integers ⟨z.val, hz_int z Q⟩ = 0
        rw [hzero, map_zero]
      · have hord := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzDE Q.val
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sub, hD_coeff_S Q.val Q.property,
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofFinset,
          ite_eq_left_iff.mpr (fun h ↦ absurd Q.property h)] at hord
        exact (Q.val.residue_eq_zero_iff_ord_pos hz0).mpr (show 0 < Q.val.ord z.val by omega)
  have hker_finrank : Module.finrank k' (LinearMap.ker ev) =
      Module.finrank k' (TauCeti.riemannRochSpace (D - E)) := by
    have hDE_le_D : D - E ≤ D :=
      sub_le_self D (TauCeti.AlgebraicGeometry.WeilDivisor.ofFinset_nonneg S)
    let eKer : LinearMap.ker ev ≃ₗ[k'] TauCeti.riemannRochSpace (D - E) :=
      { toFun := fun z ↦ ⟨z.val.val, (hker_ev_iff z.val).mp z.property⟩
        invFun := fun w ↦ ⟨⟨w.val, TauCeti.riemannRochSpace_mono hDE_le_D w.property⟩,
          (hker_ev_iff _).mpr w.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact eKer.finrank_eq
  have hpi_finrank : Module.finrank k' (∀ Q : S, Q.val.ResidueField) = ∑ Q ∈ S, Q.degree := by
    rw [Module.finrank_pi_fintype, Finset.univ_eq_attach]
    simp_rw [← TauCeti.Place.degree_eq_finrank]
    exact Finset.sum_attach S fun Q ↦ Q.degree
  have hev_range_top : LinearMap.range ev = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hker_finrank] at hrn
    have hdimD : (Module.finrank k' (TauCeti.riemannRochSpace D) : ℤ) =
        TauCeti.Divisor.degree D + 1 - TauCeti.genus k' K' := by
      rw [← TauCeti.Divisor.dim_def]; exact hRR_D
    have hdimDE : (Module.finrank k' (TauCeti.riemannRochSpace (D - E)) : ℤ) =
        TauCeti.Divisor.degree D - TauCeti.Divisor.degree E + 1 - TauCeti.genus k' K' := by
      rw [← TauCeti.Divisor.dim_def, hRR_DE, TauCeti.Divisor.degree_sub]
    have hdegE_cast : TauCeti.Divisor.degree E = ((∑ Q ∈ S, Q.degree : ℕ) : ℤ) := by
      rw [hdegE, Nat.cast_sum]
    rw [hpi_finrank]
    omega
  have haOf_ex : ∀ Q : S, ∃ a : C, Q.val ∈ Pset' a.val := fun Q ↦ by
    obtain ⟨a, ha, hQa⟩ := Finset.mem_biUnion.mp Q.property
    exact ⟨⟨a, ha⟩, hQa⟩
  let aOf : S → C := fun Q ↦ Classical.choose (haOf_ex Q)
  have haOf_mem : ∀ Q : S, Q.val ∈ Pset' (aOf Q).val := fun Q ↦ Classical.choose_spec (haOf_ex Q)
  let diag : (C → k') →ₗ[k'] (∀ Q : S, Q.val.ResidueField) :=
    { toFun := fun g Q ↦ algebraMap k' Q.val.ResidueField (g (aOf Q))
      map_add' := fun _ _ ↦ by ext Q; exact map_add _ _ _
      map_smul' := fun c g ↦ by
        ext Q
        change algebraMap k' Q.val.ResidueField (c * g (aOf Q)) =
          c • algebraMap k' Q.val.ResidueField (g (aOf Q))
        rw [map_mul, Algebra.smul_def] }
  let W : Submodule k' (∀ Q : S, Q.val.ResidueField) := LinearMap.range diag
  have hW_le : Module.finrank k' W ≤ C.card := by
    have h1 := LinearMap.finrank_range_le diag
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    exact h1
  let ψ : TauCeti.riemannRochSpace D →ₗ[k'] ((∀ Q : S, Q.val.ResidueField) ⧸ W) :=
    W.mkQ.comp ev
  have hψ_range_top : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_comp, hev_range_top, Submodule.map_top, Submodule.range_mkQ]
  have hψ_rank : ∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1) ≤
      Module.finrank k' (LinearMap.range ψ) := by
    rw [hψ_range_top, finrank_top]
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [hpi_finrank, hsumS_deg] at hq
    have hsum_split : ∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1) + C.card =
        ∑ a ∈ C, ∑ Q ∈ Pset' a, Q.degree := by
      have hCcard : C.card = ∑ _a ∈ C, (1 : ℕ) := by simp
      rw [hCcard, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ Nat.sub_add_cancel (hda_ge1 a ha)
    omega
  have hm_minpoly : (minpoly k'⟮u⟯ v).natDegree = m :=
    (Field.primitive_element_iff_minpoly_natDegree_eq k'⟮u⟯ v).mp <|
      IntermediateField.restrictScalars_injective k' <| by
        rw [IntermediateField.adjoin_simple_adjoin_simple, huv_gen,
          IntermediateField.restrictScalars_top]
  set dmin := (minpoly k'⟮u⟯ v).natDegree
  let sec : (Σ j : Fin dmin, Fin (r + 1 - j)) → K' :=
    fun q ↦ v ^ (q.1 : ℕ) * u ^ (q.2 : ℕ)
  have hsec_memD : ∀ q, sec q ∈ TauCeti.riemannRochSpace D := by
    rintro ⟨j, i⟩
    refine TauCeti.riemannRochSpace_mono ?_ (TauCeti.mul_mem_riemannRochSpace_add
      (TauCeti.pow_mem_riemannRochSpace_zsmul hv_mem_poles j)
      (TauCeti.pow_mem_riemannRochSpace_zsmul (TauCeti.mem_riemannRochSpace_poles hK' u₀) i))
    rw [← add_smul]
    exact zsmul_le_zsmul_left (TauCeti.Divisor.poles_nonneg hK' u₀) (by have := i.isLt; omega)
  have hsec_ker : ∀ q,
      (⟨sec q, hsec_memD q⟩ : TauCeti.riemannRochSpace D) ∈ LinearMap.ker ψ := by
    intro q
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun a ↦ vA a.val ^ (q.1 : ℕ) * uA a.val ^ (q.2 : ℕ), ?_⟩
    ext Q
    have hQa := haOf_mem Q
    have huvQ := hres_uv (aOf Q).val (aOf Q).property Q.val hQa
    have hu_int : u ∈ Q.val.integers :=
      Q.val.mem_integers_iff.mpr (valuation_sub_lt_one_imp_le_one huvQ.1)
    have hv_int : v ∈ Q.val.integers :=
      Q.val.mem_integers_iff.mpr (valuation_sub_lt_one_imp_le_one huvQ.2)
    have hru := residue_eq_algebraMap_of_valuation_sub_lt_one hu_int huvQ.1
    have hrv := residue_eq_algebraMap_of_valuation_sub_lt_one hv_int huvQ.2
    have hval_eq : (⟨sec q, hz_int ⟨sec q, hsec_memD q⟩ Q⟩ : Q.val.integers) =
        ⟨v, hv_int⟩ ^ (q.1 : ℕ) * ⟨u, hu_int⟩ ^ (q.2 : ℕ) := by
      ext; simp [sec]
    change algebraMap k' Q.val.ResidueField
        (vA (aOf Q).val ^ (q.1 : ℕ) * uA (aOf Q).val ^ (q.2 : ℕ)) =
      IsLocalRing.residue Q.val.integers ⟨sec q, hz_int ⟨sec q, hsec_memD q⟩ Q⟩
    simp only [hval_eq, map_mul, map_pow, hrv, hru]
  have hidx_inj : Function.Injective fun q : (Σ j : Fin dmin, Fin (r + 1 - j)) ↦
      (q.1, (q.2 : ℕ)) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [Fin.ext_iff] using h
  have hsec_li : LinearIndependent k' sec := by
    simpa only [Function.comp_def, sec] using (Transcendental.linearIndependent_mul_pow hu_tr
      (linearIndependent_pow (K := k'⟮u⟯) v)).comp _ hidx_inj
  have hker_lb : ∑ j ∈ Finset.range m, (r + 1 - j) ≤
      Module.finrank k' (LinearMap.ker ψ) := by
    have hli_ker : LinearIndependent k'
        (fun q ↦ (⟨⟨sec q, hsec_memD q⟩, hsec_ker q⟩ : LinearMap.ker ψ)) :=
      LinearIndependent.of_comp
        ((TauCeti.riemannRochSpace D).subtype.comp (LinearMap.ker ψ).subtype) hsec_li
    have hcard := hli_ker.fintype_card_le_finrank
    rw [Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ r + 1 - j), hm_minpoly] at hcard
    exact hcard
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hsum2 := Finset.sum_range_sub_mul_two r m (by omega)
  have htot : (∑ j ∈ Finset.range m, (r + 1 - j)) +
      (∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1)) ≤
      Module.finrank k' (TauCeti.riemannRochSpace D) := by omega
  have htot_int : ((∑ j ∈ Finset.range m, (r + 1 - j) : ℕ) : ℤ) +
      ((∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1) : ℕ) : ℤ) ≤
      (r : ℤ) * (m : ℤ) + 1 - (TauCeti.genus k' K' : ℤ) := by
    have hdimD : (Module.finrank k' (TauCeti.riemannRochSpace D) : ℤ) =
        (r : ℤ) * (m : ℤ) + 1 - (TauCeti.genus k' K' : ℤ) := by
      rw [← TauCeti.Divisor.dim_def, hRR_D, hdegD]
    rw [← hdimD]
    exact_mod_cast htot
  have hkey_int : 2 * ((TauCeti.genus k' K' : ℤ) +
      ((∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1) : ℕ) : ℤ)) ≤
      ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
    have hsum2_int : 2 * ((∑ j ∈ Finset.range m, (r + 1 - j) : ℕ) : ℤ) =
        (m : ℤ) * (2 * (r : ℤ) + 3 - (m : ℤ)) := by
      rw [Nat.cast_sum, mul_comm]
      exact hsum2
    nlinarith
  have hmono_int : ((m : ℤ) - 1) * ((m : ℤ) - 2) ≤ ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_ge1
    have hmd : (m : ℤ) ≤ d := by exact_mod_cast hm_le_d
    have hd2' : (2 : ℤ) ≤ d := by exact_mod_cast hd2
    nlinarith
  have hfinal_int : (2 * (TauCeti.genus k' K' +
      ∑ a ∈ C, ((∑ Q ∈ Pset' a, Q.degree) - 1)) : ℤ) ≤
      (((d - 1) * (d - 2) : ℕ) : ℤ) := by
    have hcast : (((d - 1) * (d - 2) : ℕ) : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd2]
      norm_num
    rw [hcast]
    exact hkey_int.trans hmono_int
  exact_mod_cast hfinal_int

/-- **Genus-gap inequality**: if $K / F$ is the function field of a plane curve $f(x, y) = 0$ of
total degree $d \ge 2$ with finite exact constant field $F$, and $C$ is the projective zero locus
with nonempty place fibers $\mathcal{P}_a$ ($a \in C$), then
$2(g(K) + \sum_{a \in C} (d_a - 1)) \le (d - 1)(d - 2)$. -/
private lemma two_mul_genus_add_delta_le {F : Type u} [Field F] [Fintype F]
    {K : Type u} [Field K] [Algebra F K]
    (hK : TauCeti.IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    {f : MvPolynomial (Fin 2) F} (hf0 : f ≠ 0) (hd2 : 2 ≤ f.totalDegree)
    {x y : K} (hxy : F⟮x, y⟯ = ⊤) (hfxy : aeval ![x, y] f = 0)
    (Pset : (Fin 3 → F) → Finset (TauCeti.Place F K))
    (hPset_center : ∀ a ∈ projZeroFinset f, ∀ P ∈ Pset a, IsPlaceCenterAt x y P a)
    (hPset_nonempty : ∀ a ∈ projZeroFinset f, (Pset a).Nonempty) :
    2 * (TauCeti.genus F K +
        ∑ a ∈ projZeroFinset f, ((∑ P ∈ Pset a, P.degree) - 1)) ≤
      (f.totalDegree - 1) * (f.totalDegree - 2) := by
  classical
  set d := f.totalDegree
  set C := projZeroFinset f
  have hPset_disj : Set.PairwiseDisjoint (C : Set (Fin 3 → F)) Pset := by
    intro a ha b hb hab
    change Disjoint (Pset a) (Pset b)
    rw [Finset.disjoint_left]
    intro P hPa hPb
    exact hab ((hPset_center a ha P hPa).unique (hPset_center b hb P hPb))
  have hda_ge1 : ∀ a ∈ C, 1 ≤ ∑ P ∈ Pset a, P.degree := by
    intro a ha
    obtain ⟨P, hP⟩ := hPset_nonempty a ha
    have _ : Module.Finite F P.ResidueField := P.finiteDimensional_residueField hK
    exact P.one_le_degree.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP)
  obtain ⟨K', k', hk'_fin, hcard_k', hcomp⟩ :=
    TauCeti.exists_finiteDimensional_lt_card_constantCompositum_eq_top F K (d + C.card)
  let _ : FiniteDimensional F k' := hk'_fin
  have _ : PerfectField F := inferInstance
  have _ : Algebra.IsSeparable F k' := inferInstance
  have hK' : TauCeti.IsFunctionField k' K' := hK.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' K' := hex.of_constantCompositum_eq_top hcomp
  have hgenus_eq : TauCeti.genus k' K' = TauCeti.genus F K :=
    TauCeti.genus_eq_genus_of_constantCompositum_eq_top hK hex hcomp
  have hx'y'_gen : k'⟮algebraMap K K' x, algebraMap K K' y⟯ = ⊤ := by
    have himg : (algebraMap K K') '' ({x, y} : Set K) =
        ({algebraMap K K' x, algebraMap K K' y} : Set K') := by
      ext z; simp
    rw [← himg]
    exact TauCeti.adjoin_image_eq_top_of_constantCompositum_eq_top hxy hcomp
  let Pset' : (Fin 3 → F) → Finset (TauCeti.Place k' K') := fun a ↦
    (Pset a).biUnion fun P ↦
      (TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK hcomp P).toFinset
  have hPset'_mem : ∀ a Q, Q ∈ Pset' a ↔ Q.restrict F K ∈ Pset a := by
    intro a Q
    simp only [Pset', Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨P, hP, hQP⟩ ↦ hQP ▸ hP, fun hQ ↦ ⟨Q.restrict F K, hQ, rfl⟩⟩
  have hPset'_disj : Set.PairwiseDisjoint (C : Set (Fin 3 → F)) Pset' := by
    intro a ha b hb hab
    change Disjoint (Pset' a) (Pset' b)
    rw [Finset.disjoint_left]
    intro Q hQa hQb
    rw [hPset'_mem] at hQa hQb
    exact Finset.disjoint_left.mp (hPset_disj ha hb hab) hQa hQb
  have hPset'_deg : ∀ a, ∑ Q ∈ Pset' a, Q.degree = ∑ P ∈ Pset a, P.degree := by
    intro a
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      have hfin := TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK hcomp P
      have hsum := TauCeti.Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
        hK hex hcomp P
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
      exact hsum
    · intro P₁ _ P₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro Q h1 h2
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.symm.trans h2)
  have hPset'_center : ∀ a ∈ C, ∀ Q ∈ Pset' a, IsPlaceCenterAt x y (Q.restrict F K) a :=
    fun a ha Q hQ ↦ hPset_center a ha (Q.restrict F K) ((hPset'_mem a Q).mp hQ)
  obtain ⟨u₀, v, uA, vA, hu_tr, huv_gen, hm_le_d, hv_mem, hres_uv⟩ :=
    exists_good_coords_of_lt_card hK' hf0 hfxy hx'y'_gen Pset' hPset'_center hcard_k'
  have hbound := two_mul_genus_add_delta_le_of_good_coords hK' hex' hd2 C Pset' hPset'_disj
    (fun a ha ↦ (hPset'_deg a).symm ▸ hda_ge1 a ha) u₀ v uA vA hu_tr huv_gen hm_le_d hv_mem
    hres_uv
  rw [hgenus_eq] at hbound
  convert hbound using 3
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (· - 1) (hPset'_deg a).symm

end GenusGapHelpers

/-! ### 2. Assembly of the Aubry--Perret bound -/

section Assembly

/-- **Aubry--Perret Singular Plane Curve Bound**: for every finite field $F$ of cardinality
$q = |F|$ and every geometrically irreducible bivariate polynomial $f \in F[X_0, X_1]$ of total
degree $d = \deg(f)$,
$$|N_F(f) - q| \le (d - 1)(d - 2)\sqrt{q} + (d - 1).$$ -/
theorem abs_affineHypersurfaceCard_sub_card_le_aubryPerret_of_isAbsolutelyIrreducible
    {F : Type u} [Field F] [Fintype F] {f : MvPolynomial (Fin 2) F}
    (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        ((f.totalDegree : ℝ) - 1) := by
  classical
  have hd_pos : 1 ≤ f.totalDegree := hf.totalDegree_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd_gt1
  · have hcard := affineHypersurfaceCard_of_totalDegree_eq_one hd1.symm
    rw [Fintype.card_fin] at hcard
    simp [hcard, ← hd1]
  · have hd2 : 2 ≤ f.totalDegree := hd_gt1
    set d := f.totalDegree
    set q : ℕ := Fintype.card F
    have hprime : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr hf.irreducible.prime
    let _ : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))).IsPrime := hprime
    obtain ⟨_, hker, hgen, hx_tr, hy_tr, hK, hex⟩ := curveFunctionField_data hf hd2
    set R := MvPolynomial (Fin 2) F ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) F))
    set K := FractionRing R
    set π : MvPolynomial (Fin 2) F →ₐ[F] K :=
      (IsScalarTower.toAlgHom F R K).comp (Ideal.Quotient.mkₐ F (Ideal.span {f}))
    set x : K := π (X 0)
    set y : K := π (X 1)
    have hfxy : aeval ![x, y] f = 0 := by
      have : f ∈ RingHom.ker (aeval ![x, y] : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom := by
        rw [hker]; exact Ideal.subset_span rfl
      exact this
    set C := projZeroFinset f
    let Pset : (Fin 3 → F) → Finset (TauCeti.Place F K) := fun a ↦
      (finite_setOf_isPlaceCenterAt hK hx_tr hy_tr a).toFinset
    have hPset_mem : ∀ a P, P ∈ Pset a ↔ IsPlaceCenterAt x y P a := fun a P ↦
      Set.Finite.mem_toFinset _
    have hPset_center : ∀ a ∈ C, ∀ P ∈ Pset a, IsPlaceCenterAt x y P a := fun a _ P hP ↦
      (hPset_mem a P).mp hP
    have hPset_nonempty : ∀ a ∈ C, (Pset a).Nonempty := by
      intro a ha
      simp only [C, mem_projZeroFinset] at ha
      obtain ⟨P, hP⟩ := exists_place_isPlaceCenterAt hK hf.ne_zero hx_tr hy_tr hker ha.1 ha.2
      exact ⟨P, (hPset_mem a P).mpr hP⟩
    let Rset : (Fin 3 → F) → Finset (TauCeti.Place F K) := fun a ↦
      (Pset a).filter fun P ↦ P.degree = 1
    have hRset_disj : Set.PairwiseDisjoint (C : Set (Fin 3 → F)) Rset := by
      intro a ha b hb hab
      change Disjoint (Rset a) (Rset b)
      rw [Finset.disjoint_left]
      intro P hPa hPb
      simp only [Rset, Finset.mem_filter] at hPa hPb
      exact hab ((hPset_center a ha P hPa.1).unique (hPset_center b hb P hPb.1))
    have hrat_eq : TauCeti.rationalPlaceCard hK = ∑ a ∈ C, (Rset a).card := by
      have hset : {P : TauCeti.Place F K | P.degree = 1} = (C.biUnion Rset : Set _) := by
        ext P
        simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
          Rset, Finset.mem_filter, hPset_mem]
        constructor
        · intro hPdeg
          obtain ⟨a, ha⟩ := exists_center_of_degree_eq_one x y hPdeg
          refine ⟨a, ?_, ha, hPdeg⟩
          simp only [C, mem_projZeroFinset]
          exact ⟨ha.isNormalizedProj, ha.homEval_eq_zero hfxy⟩
        · rintro ⟨_, _, _, hPdeg⟩
          exact hPdeg
      rw [TauCeti.rationalPlaceCard_def, hset, Set.ncard_coe_finset,
        Finset.card_biUnion hRset_disj]
    set delta : ℕ := ∑ a ∈ C, ((∑ P ∈ Pset a, P.degree) - 1)
    have hfiber_diff : ∀ a ∈ C,
        |(1 : ℤ) - ((Rset a).card : ℤ)| ≤
          (((∑ P ∈ Pset a, P.degree) - 1 : ℕ) : ℤ) := by
      intro a ha
      have hsum_ge : (Rset a).card ≤ ∑ P ∈ Pset a, P.degree := by
        calc (Rset a).card = ∑ _P ∈ Rset a, 1 := by simp
          _ = ∑ P ∈ Rset a, P.degree :=
              Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2.symm
          _ ≤ ∑ P ∈ Pset a, P.degree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rcases Nat.eq_zero_or_pos (Rset a).card with hr0 | hrpos
      · obtain ⟨P, hP⟩ := hPset_nonempty a ha
        have _ : Module.Finite F P.ResidueField := P.finiteDimensional_residueField hK
        have hP_ge1 : 1 ≤ P.degree := P.one_le_degree
        have hP_ne1 : P.degree ≠ 1 := by
          intro h1
          have hmem : P ∈ Rset a := Finset.mem_filter.mpr ⟨hP, h1⟩
          have hpos : 0 < (Rset a).card := Finset.card_pos.mpr ⟨P, hmem⟩
          omega
        have hsum_ge2 : 2 ≤ ∑ Q ∈ Pset a, Q.degree :=
          (by omega : 2 ≤ P.degree).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hP)
        rw [hr0]; norm_num; omega
      · rw [abs_le]
        constructor <;> omega
    have hC_sub_N : |(C.card : ℤ) - (TauCeti.rationalPlaceCard hK : ℤ)| ≤ (delta : ℤ) := by
      have hdiff_eq : (C.card : ℤ) - (TauCeti.rationalPlaceCard hK : ℤ) =
          ∑ a ∈ C, ((1 : ℤ) - ((Rset a).card : ℤ)) := by
        rw [hrat_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Nat.cast_sum]
      rw [hdiff_eq]
      calc |∑ a ∈ C, ((1 : ℤ) - ((Rset a).card : ℤ))|
          ≤ ∑ a ∈ C, |(1 : ℤ) - ((Rset a).card : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ C, (((∑ P ∈ Pset a, P.degree) - 1 : ℕ) : ℤ) :=
            Finset.sum_le_sum hfiber_diff
        _ = (delta : ℤ) := by rw [Nat.cast_sum]
    have hHW := TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hK hex
    rw [Nat.card_eq_fintype_card] at hHW
    have hgap := two_mul_genus_add_delta_le hK hex hf.ne_zero hd2 hgen hfxy Pset
      hPset_center hPset_nonempty
    have hC_split := card_projZeroFinset_eq_add f
    have hC_inf_le := card_projZeroFinset_inf_le hf.ne_zero
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hC_sub_N_real :
        |(C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)| ≤ (delta : ℝ) := by
      exact_mod_cast hC_sub_N
    have hgap_real : 2 * ((TauCeti.genus F K : ℝ) + (delta : ℝ)) ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      have hcast : (((d - 1) * (d - 2) : ℕ) : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd2]
        norm_num
      rw [← hcast]
      exact_mod_cast hgap
    have hC_bound : |(C.card : ℝ) - ((q : ℝ) + 1)| ≤
        ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) := by
      have htri : |(C.card : ℝ) - ((q : ℝ) + 1)| ≤
          |(C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)| +
            |(TauCeti.rationalPlaceCard hK : ℝ) - ((q : ℝ) + 1)| := by
        have : (C.card : ℝ) - ((q : ℝ) + 1) =
            ((C.card : ℝ) - (TauCeti.rationalPlaceCard hK : ℝ)) +
              ((TauCeti.rationalPlaceCard hK : ℝ) - ((q : ℝ) + 1)) := by ring
        rw [this]; exact abs_add_le _ _
      have hdelta_le : (delta : ℝ) ≤ 2 * (delta : ℝ) * Real.sqrt (q : ℝ) := by
        have hdn : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg delta
        nlinarith
      have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
      have hmul : 2 * ((TauCeti.genus F K : ℝ) + (delta : ℝ)) * Real.sqrt (q : ℝ) ≤
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) :=
        mul_le_mul_of_nonneg_right hgap_real hsqrt_nonneg
      linarith
    set Ninf : ℕ := ((projZeroFinset f).filter fun a ↦ a 2 = 0).card
    have haff_eq : (affineHypersurfaceCard F f : ℝ) - (q : ℝ) =
        ((C.card : ℝ) - ((q : ℝ) + 1)) + (1 - (Ninf : ℝ)) := by
      have hsplit_real : (C.card : ℝ) = (affineHypersurfaceCard F f : ℝ) + (Ninf : ℝ) := by
        exact_mod_cast hC_split
      linarith
    have hinf_abs : |1 - (Ninf : ℝ)| ≤ (d : ℝ) - 1 := by
      have hNinf_le : (Ninf : ℝ) ≤ (d : ℝ) := by exact_mod_cast hC_inf_le
      have hNinf_nn : (0 : ℝ) ≤ (Ninf : ℝ) := Nat.cast_nonneg Ninf
      have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      rw [abs_le]
      constructor <;> linarith
    rw [haff_eq]
    exact (abs_add_le _ _).trans (add_le_add hC_bound hinf_abs)

end Assembly

end MvPolynomial
