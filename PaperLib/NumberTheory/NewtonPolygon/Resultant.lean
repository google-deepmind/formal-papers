module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.NumberTheory.NewtonPolygon.Roots
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Tropical Resultant Intersection Formulas and Discriminant Valuation Bounds

Over any field `K` with `v : AddValuation K (WithTop ℝ)`, extending `v` across a finite splitting
extension expresses `v (f.resultant g)` and `v f.discr` via `f.newtonSlopes v`, `g.newtonSlopes v`
without completeness or base-field splitting assumptions.

## Main declarations

* `AddValuation.exists_extension_of_isAlgebraic`: algebraic extension of real additive valuations.
* `Polynomial.tropicalResultant`, `Polynomial.tropicalResultant_le_addValuation_resultant`,
  `Polynomial.addValuation_resultant_eq_tropicalResultant_of_disjoint`: tropical resultant pairing,
  universal lower bound, and disjoint-slope exactness (`Polynomial.le_addValuation_resultant_...`
  and `Polynomial.addValuation_resultant_eq_of_forall_mem_newtonSlopes_eq` for pure slopes).
* `Polynomial.le_addValuation_discr_of_newtonSlopes`,
  `Polynomial.addValuation_discr_eq_of_forall_mem_newtonSlopes_eq`,
  `Polynomial.addValuation_discr_eq_of_coprime_newtonSlopes`,
  `Polynomial.addValuation_discr_of_eisenstein`: sorted-slope discriminant lower bound, pure
  Swan-Eisenstein formulas, and tame coprime-slope and Eisenstein corollaries.
-/

public section

open TauCeti

namespace AddValuation
section AlgebraicExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem exists_valuationSubring_comap (v : AddValuation K (WithTop ℝ)) :
    ∃ W : ValuationSubring L,
      W.comap (algebraMap K L) = (AddValuation.toValuation v).valuationSubring := by
  set O := (AddValuation.toValuation v).valuationSubring
  have hker : RingHom.ker ((algebraMap K L).comp O.subtype) ≤ IsLocalRing.maximalIdeal O :=
    fun x hx ↦ (Subtype.ext ((_root_.map_eq_zero (algebraMap K L)).mp hx) : x = 0) ▸ zero_mem _
  obtain ⟨W, hmem, hnon⟩ := RingHom.exists_valuationSubring_mem_and_image_subset_nonunits
    ((algebraMap K L).comp O.subtype) (IsLocalRing.maximalIdeal.isMaximal O).ne_top hker
  exact ⟨W, ValuationSubring.comap_eq_of_map_maximalIdeal_le (RingHom.id O)
    ((algebraMap K L).comp O.subtype) (by simp) hmem hnon (algebraMap K L) fun _ ↦ rfl⟩

private theorem valuation_algebraMap_le_iff {v : AddValuation K (WithTop ℝ)}
    {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = (AddValuation.toValuation v).valuationSubring)
    {a b : K} (hb : b ≠ 0) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔ v b ≤ v a := by
  have hbL : W.valuation (algebraMap K L b) ≠ 0 :=
    (W.valuation.ne_zero_iff).mpr fun h ↦ hb ((_root_.map_eq_zero _).mp h)
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr hbL), ← map_div₀, ← map_div₀, W.valuation_le_one_iff,
    ← ValuationSubring.mem_comap, hW, Valuation.mem_valuationSubring_iff]
  change (0 : WithTop ℝ) ≤ v (a / b) ↔ v b ≤ v a
  have hmul : v (a / b) + v b = v a := by rw [← v.map_mul, div_mul_cancel₀ _ hb]
  obtain ⟨rb, hrb⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hb); rw [← hrb] at hmul ⊢
  cases hab : v (a / b) with
  | top => rw [hab, top_add] at hmul; rw [← hmul]; simp
  | coe rab =>
    rw [hab, ← WithTop.coe_add] at hmul; rw [← hmul, ← WithTop.coe_zero, WithTop.coe_le_coe,
      WithTop.coe_le_coe]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem exists_pow_valuation_eq_algebraMap [Algebra.IsAlgebraic K L]
    (W : ValuationSubring L) {z : L} (hz : z ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c : K, c ≠ 0 ∧ W.valuation (z ^ k) = W.valuation (algebraMap K L c) := by
  set P := minpoly K z; have hP0 : P.coeff 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    rcases (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).isUnit_or_isUnit hQ with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu; have hae := minpoly.aeval K z
      rw [show minpoly K z = P from rfl, hQ, _root_.map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, mul_eq_zero] at hae
      exact hz (hae.resolve_right fun hc0 ↦ hc.ne_zero ((_root_.map_eq_zero _).mp hc0))
  have hsum0 : W.valuation (∑ i ∈ P.support, algebraMap K L (P.coeff i) * z ^ i) = 0 := by
    have hae := minpoly.aeval K z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hae
    rw [hae, Valuation.map_zero]
  have h0_ne : W.valuation (algebraMap K L (P.coeff 0) * z ^ 0) ≠ 0 := (W.valuation.ne_zero_iff).mpr
    (by simpa using fun h ↦ hP0 ((_root_.map_eq_zero (algebraMap K L)).mp h))
  obtain ⟨m, hm_mem, n, hn_mem, hne, -, -, heq⟩ :=
    W.valuation.exists_map_eq_of_map_sum_eq_zero (Polynomial.mem_support_iff.mpr hP0) h0_ne hsum0
  have hstep : ∀ {i j : ℕ}, j < i → P.coeff i ≠ 0 → P.coeff j ≠ 0 →
      W.valuation (algebraMap K L (P.coeff i) * z ^ i) =
        W.valuation (algebraMap K L (P.coeff j) * z ^ j) →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ c : K, c ≠ 0 ∧ W.valuation (z ^ k) = W.valuation (algebraMap K L c) := by
    intro i j hij hci hcj hval; refine ⟨i - j, by omega, P.coeff j / P.coeff i,
      div_ne_zero hcj hci, ?_⟩
    have hzj : W.valuation (z ^ j) ≠ 0 := (W.valuation.ne_zero_iff).mpr (pow_ne_zero j hz)
    have hciL : W.valuation (algebraMap K L (P.coeff i)) ≠ 0 :=
      (W.valuation.ne_zero_iff).mpr fun h ↦ hci ((_root_.map_eq_zero _).mp h)
    have hval1 : W.valuation (algebraMap K L (P.coeff i) * z ^ (i - j)) * W.valuation (z ^ j) =
        W.valuation (algebraMap K L (P.coeff j)) * W.valuation (z ^ j) := by
      rw [← Valuation.map_mul, ← Valuation.map_mul, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hij.le]; exact hval
    have hval2 := mul_right_cancel₀ hzj hval1
    rw [Valuation.map_mul] at hval2; rw [map_div₀, map_div₀, eq_div_iff hciL, mul_comm]; exact hval2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep hlt (Polynomial.mem_support_iff.mp hn_mem) (Polynomial.mem_support_iff.mp hm_mem)
      heq.symm
  · exact hstep hgt (Polynomial.mem_support_iff.mp hm_mem) (Polynomial.mem_support_iff.mp hn_mem)
      heq

private theorem untop₀_pow_real {v : AddValuation K (WithTop ℝ)} {c : K} (hc : c ≠ 0) (n : ℕ) :
    (v (c ^ n)).untop₀ = (n : ℝ) * (v c).untop₀ := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hc)
  rw [v.map_pow, ← hr, ← WithTop.coe_nsmul, WithTop.untop₀_coe, WithTop.untop₀_coe, nsmul_eq_mul]

private theorem valuation_pow_algebraMap_pow (W : ValuationSubring L) {z : L} {k m : ℕ} {c : K}
    (h : W.valuation (z ^ k) = W.valuation (algebraMap K L c)) :
    W.valuation (algebraMap K L (c ^ m)) = (W.valuation z) ^ (k * m) := by
  rw [_root_.map_pow, Valuation.map_pow W.valuation, ← h, Valuation.map_pow W.valuation z k,
    ← pow_mul]

private theorem div_le_div_of_pow_valuation {v : AddValuation K (WithTop ℝ)}
    {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = (AddValuation.toValuation v).valuationSubring)
    {x y : L} (hle : W.valuation y ≤ W.valuation x) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₁ : W.valuation (x ^ k₁) = W.valuation (algebraMap K L c₁))
    (h₂ : W.valuation (y ^ k₂) = W.valuation (algebraMap K L c₂)) :
    (v c₁).untop₀ / (k₁ : ℝ) ≤ (v c₂).untop₀ / (k₂ : ℝ) := by
  have hpow_le : W.valuation (algebraMap K L (c₂ ^ k₁)) ≤
      W.valuation (algebraMap K L (c₁ ^ k₂)) := by
    rw [valuation_pow_algebraMap_pow W h₂, valuation_pow_algebraMap_pow W h₁, mul_comm k₂ k₁]
    exact pow_le_pow_left₀ zero_le hle _
  have hv_le := (valuation_algebraMap_le_iff hW (pow_ne_zero k₂ hc₁)).mp hpow_le
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (pow_ne_zero k₂ hc₁))
  obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (pow_ne_zero k₁ hc₂))
  have huntop_le : (v (c₁ ^ k₂)).untop₀ ≤ (v (c₂ ^ k₁)).untop₀ := by
    rw [← hr₁, ← hr₂] at hv_le ⊢; exact WithTop.coe_le_coe.mp hv_le
  rw [untop₀_pow_real hc₁, untop₀_pow_real hc₂] at huntop_le
  rw [div_le_div_iff₀ (by exact_mod_cast hk₁) (by exact_mod_cast hk₂)]; linarith

/-- Every `v : AddValuation K (WithTop ℝ)` on a field `K` extends across any algebraic field
extension `L / K` to `w : AddValuation L (WithTop ℝ)` restricting to `v` on `K`. -/
theorem exists_extension_of_isAlgebraic [Algebra.IsAlgebraic K L]
    (v : AddValuation K (WithTop ℝ)) :
    ∃ w : AddValuation L (WithTop ℝ), ∀ x : K, w (algebraMap K L x) = v x := by
  classical
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap (L := L) v
  have hex := fun {z : L} (hz : z ≠ 0) ↦ exists_pow_valuation_eq_algebraMap (K := K) W hz
  let f : L → WithTop ℝ := fun z ↦ if hz : z = 0 then ⊤ else
    (((v (Classical.choose (Classical.choose_spec (hex hz)).2)).untop₀ /
      ((Classical.choose (hex hz) : ℕ) : ℝ) : ℝ) : WithTop ℝ)
  have hf_spec : ∀ {z : L} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) {c : K} (hc : c ≠ 0),
      W.valuation (z ^ k) = W.valuation (algebraMap K L c) →
      f z = (((v c).untop₀ / (k : ℝ) : ℝ) : WithTop ℝ) := by
    intro z hz k hk c hc heq; dsimp only [f]; rw [dite_eq_right hz, WithTop.coe_eq_coe]
    have hk₀ := (Classical.choose_spec (hex hz)).1
    have hc₀ := Classical.choose_spec (Classical.choose_spec (hex hz)).2
    exact le_antisymm (div_le_div_of_pow_valuation hW le_rfl hk₀ hk hc₀.1 hc hc₀.2 heq)
      (div_le_div_of_pow_valuation hW le_rfl hk hk₀ hc hc₀.1 heq hc₀.2)
  have hf0 : f 0 = ⊤ := dite_eq_left rfl
  have hf_alg : ∀ x : K, f (algebraMap K L x) = v x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · rw [_root_.map_zero, hf0, v.map_zero]
    have hxL : algebraMap K L x ≠ 0 := fun h ↦ hx ((_root_.map_eq_zero _).mp h)
    rw [hf_spec hxL le_rfl hx (by rw [pow_one])]
    simp [WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx)]
  have hf1 : f 1 = 0 := by rw [← (algebraMap K L).map_one, hf_alg, v.map_one]
  have hf_mul : ∀ x y : L, f (x * y) = f x + f y := fun x y ↦ by
    rcases eq_or_ne x 0 with rfl | hx; · simp [hf0]
    rcases eq_or_ne y 0 with rfl | hy; · simp [hf0]
    obtain ⟨k₁, hk₁, c₁, hc₁, h₁⟩ := hex hx; obtain ⟨k₂, hk₂, c₂, hc₂, h₂⟩ := hex hy
    have hc12 : c₁ ^ k₂ * c₂ ^ k₁ ≠ 0 := mul_ne_zero (pow_ne_zero k₂ hc₁) (pow_ne_zero k₁ hc₂)
    have heq12 : W.valuation ((x * y) ^ (k₁ * k₂)) =
        W.valuation (algebraMap K L (c₁ ^ k₂ * c₂ ^ k₁)) := by
      rw [mul_pow, Valuation.map_mul, Valuation.map_pow W.valuation x,
        Valuation.map_pow W.valuation y, _root_.map_mul, Valuation.map_mul,
        valuation_pow_algebraMap_pow W h₁, valuation_pow_algebraMap_pow W h₂, mul_comm k₂ k₁]
    rw [hf_spec (mul_ne_zero hx hy) (Nat.mul_le_mul hk₁ hk₂) hc12 heq12,
      hf_spec hx hk₁ hc₁ h₁, hf_spec hy hk₂ hc₂ h₂, ← WithTop.coe_add, WithTop.coe_eq_coe]
    obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (pow_ne_zero k₂ hc₁))
    obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (pow_ne_zero k₁ hc₂))
    have hvc : (v (c₁ ^ k₂ * c₂ ^ k₁)).untop₀ =
        (k₂ : ℝ) * (v c₁).untop₀ + (k₁ : ℝ) * (v c₂).untop₀ := by
      rw [v.map_mul, ← untop₀_pow_real hc₁, ← untop₀_pow_real hc₂, ← hr₁, ← hr₂,
        ← WithTop.coe_add, WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hk₁0 : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk₂0 : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [hvc, Nat.cast_mul]; field_simp
  have hf_le : ∀ x y : L, W.valuation y ≤ W.valuation x → f x ≤ f y := fun x y hle ↦ by
    rcases eq_or_ne y 0 with rfl | hy; · rw [hf0]; exact le_top
    have hx : x ≠ 0 := fun h0 ↦ hy (by rwa [h0, Valuation.map_zero, nonpos_iff_eq_zero,
      Valuation.zero_iff] at hle)
    obtain ⟨k₁, hk₁, c₁, hc₁, h₁⟩ := hex hx; obtain ⟨k₂, hk₂, c₂, hc₂, h₂⟩ := hex hy
    rw [hf_spec hx hk₁ hc₁ h₁, hf_spec hy hk₂ hc₂ h₂, WithTop.coe_le_coe]
    exact div_le_div_of_pow_valuation hW hle hk₁ hk₂ hc₁ hc₂ h₁ h₂
  have hf_add : ∀ x y : L, min (f x) (f y) ≤ f (x + y) := fun x y ↦ by
    have hmax := W.valuation.map_add x y
    rcases le_total (W.valuation x) (W.valuation y) with hxy | hyx
    · rw [max_eq_right hxy] at hmax; exact (min_le_right _ _).trans (hf_le y (x + y) hmax)
    · rw [max_eq_left hyx] at hmax; exact (min_le_left _ _).trans (hf_le x (x + y) hmax)
  exact ⟨AddValuation.of f hf0 hf1 hf_add hf_mul, hf_alg⟩

end AlgebraicExtension
end AddValuation
namespace Polynomial
section TropicalResultant

variable {K : Type*} [Field K]

/-- Tropical resultant pairing `f.tropicalResultant g v`: `⊤` if `f = 0`, `g = 0`, or both vanish
at `0`, and otherwise the tropical intersection number of leading coefficients, orders at `0`, and
finite Newton slopes. -/
noncomputable def tropicalResultant (f g : K[X]) (v : AddValuation K (WithTop ℝ)) : WithTop ℝ := by
  classical
  exact if f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0) then ⊤
  else ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
    f.natTrailingDegree * ((g.newtonSlopes v).map Neg.neg).sum +
    g.natTrailingDegree * ((f.newtonSlopes v).map Neg.neg).sum +
    ((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum : ℝ) : WithTop ℝ)

/-- Definitional unfolding equation for `Polynomial.tropicalResultant`. -/
theorem tropicalResultant_def (f g : K[X]) (v : AddValuation K (WithTop ℝ)) :
    f.tropicalResultant g v = by
      classical
      exact if f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0) then ⊤
      else ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
        f.natTrailingDegree * ((g.newtonSlopes v).map Neg.neg).sum +
        g.natTrailingDegree * ((f.newtonSlopes v).map Neg.neg).sum +
        ((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum : ℝ) :
          WithTop ℝ) := (rfl)

/-- The tropical resultant of `0` and `g` is `⊤`. -/
@[simp, grind =] theorem tropicalResultant_zero_left (g : K[X]) (v : AddValuation K (WithTop ℝ)) :
    (0 : K[X]).tropicalResultant g v = ⊤ := by simp [tropicalResultant_def]

/-- The tropical resultant of `f` and `0` is `⊤`. -/
@[simp, grind =] theorem tropicalResultant_zero_right (f : K[X]) (v : AddValuation K (WithTop ℝ)) :
    f.tropicalResultant 0 v = ⊤ := by simp [tropicalResultant_def]

/-- When both `f` and `g` vanish at `0`, their tropical resultant is `⊤`. -/
theorem tropicalResultant_eq_top_of_coeff_zero_eq_zero {f g : K[X]} (hf0 : f.coeff 0 = 0)
    (hg0 : g.coeff 0 = 0) (v : AddValuation K (WithTop ℝ)) :
    f.tropicalResultant g v = ⊤ := by simp [tropicalResultant_def, hf0, hg0]

/-- Explicit finite formula for `f.tropicalResultant g v` when `f ≠ 0`, `g ≠ 0`, and `f`, `g` do
not both vanish at `0`. -/
theorem tropicalResultant_of_ne_zero {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h0 : f.coeff 0 ≠ 0 ∨ g.coeff 0 ≠ 0) (v : AddValuation K (WithTop ℝ)) :
    f.tropicalResultant g v =
      ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
        f.natTrailingDegree * ((g.newtonSlopes v).map Neg.neg).sum +
        g.natTrailingDegree * ((f.newtonSlopes v).map Neg.neg).sum +
        ((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum : ℝ) :
          WithTop ℝ) := by
  classical
  have hcond : ¬(f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0)) := by tauto
  rw [tropicalResultant_def, ite_eq_right hcond]

/-- Simplified formula for `f.tropicalResultant g v` when both `f` and `g` have nonzero constant
term, dropping the `natTrailingDegree` terms. -/
theorem tropicalResultant_of_coeff_zero_ne_zero {f g : K[X]} (hf0 : f.coeff 0 ≠ 0)
    (hg0 : g.coeff 0 ≠ 0) (v : AddValuation K (WithTop ℝ)) : f.tropicalResultant g v =
      ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
        ((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum : ℝ) :
          WithTop ℝ) := by
  rw [tropicalResultant_of_ne_zero (fun h ↦ hf0 (by simp [h])) (fun h ↦ hg0 (by simp [h]))
      (Or.inl hf0), natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0,
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg0]; simp

/-- Symmetry of the tropical resultant pairing: `f.tropicalResultant g v = g.tropicalResultant f v`.
-/
theorem tropicalResultant_comm (f g : K[X]) (v : AddValuation K (WithTop ℝ)) :
    f.tropicalResultant g v = g.tropicalResultant f v := by
  classical
  rw [tropicalResultant_def, tropicalResultant_def]
  by_cases h : f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0)
  · rw [ite_eq_left h, ite_eq_left (by tauto)]
  · rw [ite_eq_right h, ite_eq_right (by tauto), WithTop.coe_eq_coe]
    have hprod : ((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum =
        ((g.newtonSlopes v ×ˢ f.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum := by
      rw [← Multiset.map_swap_product (f.newtonSlopes v) (g.newtonSlopes v), Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ by simp [min_comm])
    rw [hprod]; ring

private theorem natTrailingDegree_map_field {L : Type*} [Field L] (φ : K →+* L) (f : K[X]) :
    (f.map φ).natTrailingDegree = f.natTrailingDegree := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  refine le_antisymm (natTrailingDegree_le_of_ne_zero fun h0 ↦ ?_)
    (natTrailingDegree_le_of_ne_zero fun h0 ↦ ?_)
  · rw [coeff_map] at h0
    exact Polynomial.trailingCoeff_ne_zero.mpr hf (φ.injective (h0.trans φ.map_zero.symm))
  · have htr_ne := Polynomial.trailingCoeff_ne_zero.mpr (Polynomial.map_ne_zero (f := φ) hf)
    rw [trailingCoeff, coeff_map, h0, φ.map_zero] at htr_ne; exact htr_ne rfl

/-- The tropical resultant is invariant under any valuation-preserving field homomorphism
`φ : K →+* L`. -/
theorem tropicalResultant_map {L : Type*} [Field L] (φ : K →+* L)
    {v : AddValuation K (WithTop ℝ)} {w : AddValuation L (WithTop ℝ)}
    (hφ : ∀ x, w (φ x) = v x) (f g : K[X]) :
    (f.map φ).tropicalResultant (g.map φ) w = f.tropicalResultant g v := by
  classical
  have hcond : (f.map φ = 0 ∨ g.map φ = 0 ∨ ((f.map φ).coeff 0 = 0 ∧ (g.map φ).coeff 0 = 0)) ↔
      (f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0)) := by
    simp [Polynomial.map_eq_zero_iff φ.injective, coeff_map]
  rw [tropicalResultant_def, tropicalResultant_def]
  by_cases h : f = 0 ∨ g = 0 ∨ (f.coeff 0 = 0 ∧ g.coeff 0 = 0)
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h, natDegree_map_eq_of_injective φ.injective,
      natDegree_map_eq_of_injective φ.injective, natTrailingDegree_map_field φ f,
      natTrailingDegree_map_field φ g, leadingCoeff_map_of_injective φ.injective,
      leadingCoeff_map_of_injective φ.injective, hφ, hφ,
      newtonSlopes_map f v φ hφ, newtonSlopes_map g v φ hφ]

private theorem resultant_eq_leadingCoeff_pow_mul_prod_roots_sub
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hfs : f.Splits) (hgs : g.Splits) :
    f.resultant g = f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
      ((f.roots ×ˢ g.roots).map (fun ij ↦ ij.1 - ij.2)).prod := by
  classical
  have hflc := leadingCoeff_ne_zero.mpr hf; have hglc := leadingCoeff_ne_zero.mpr hg
  set fm := C f.leadingCoeff⁻¹ * f; set gm := C g.leadingCoeff⁻¹ * g
  have hfm : fm.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hflc]
  have hgm : gm.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hglc]
  have hfm_deg := natDegree_C_mul (p := f) (inv_ne_zero hflc)
  have hgm_deg := natDegree_C_mul (p := g) (inv_ne_zero hglc)
  conv_lhs => rw [show f = C f.leadingCoeff * fm by simp [fm, ← mul_assoc, ← C_mul, hflc],
    show g = C g.leadingCoeff * gm by simp [gm, ← mul_assoc, ← C_mul, hglc]]
  rw [natDegree_C_mul hflc, natDegree_C_mul hglc, resultant_C_mul_left, resultant_C_mul_right,
    ← hfm_deg, ← hgm_deg, resultant_eq_prod_roots_sub fm gm hfm hgm (.mul (.C _) hfs)
      (.mul (.C _) hgs), hfm_deg, hgm_deg, roots_C_mul f (inv_ne_zero hflc),
    roots_C_mul g (inv_ne_zero hglc)]; ring

private theorem addValuation_multiset_prod {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop ℝ)) (s : Multiset R) : v s.prod = (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [v.map_one]
  | cons a s ih => simp [v.map_mul, ih]

private theorem sum_coe_multiset (s : Multiset ℝ) :
    (s.map (fun r : ℝ ↦ (r : WithTop ℝ))).sum = (s.sum : WithTop ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, WithTop.coe_add]

private theorem map_sprod_multiset {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) : (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product,
      Multiset.map_add, ih, Multiset.map_map, Multiset.map_map]; rfl

private theorem sum_replicate_add_filter_sprod [DecidableEq K] (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (h0 : f.coeff 0 ≠ 0 ∨ g.coeff 0 ≠ 0) (M : (K × K) → WithTop ℝ)
    (hM0L : ∀ b : K, b ≠ 0 → M (0, b) = v b) (hM0R : ∀ a : K, a ≠ 0 → M (a, 0) = v a) :
    ((f.roots ×ˢ g.roots).map M).sum = f.natTrailingDegree • ((g.roots.filter (· ≠ 0)).map v).sum +
        g.natTrailingDegree • ((f.roots.filter (· ≠ 0)).map v).sum +
        (((f.roots.filter (· ≠ 0)) ×ˢ (g.roots.filter (· ≠ 0))).map M).sum := by
  have hroots : ∀ p : K[X], p.roots = Multiset.replicate p.natTrailingDegree 0 +
      p.roots.filter (· ≠ 0) := fun p ↦ by
    rw [← count_zero_roots p, ← Multiset.filter_eq', eq_comm]
    exact Multiset.filter_add_not (· = 0) p.roots
  set Rf := f.roots.filter (· ≠ 0); set Rg := g.roots.filter (· ≠ 0)
  rw [hroots f, hroots g, Multiset.add_product, Multiset.product_add, Multiset.product_add]
  simp only [Multiset.map_add, Multiset.sum_add]
  have h00 : ((Multiset.replicate f.natTrailingDegree (0 : K) ×ˢ
      Multiset.replicate g.natTrailingDegree (0 : K)).map M).sum = 0 := by
    rcases h0 with hf0 | hg0 <;> simp [natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ‹_›]
  have hrepL : ∀ (k : ℕ) (S : Multiset K) (N : K × K → WithTop ℝ), (∀ x ∈ S, N (0, x) = v x) →
      ((Multiset.replicate k (0 : K) ×ˢ S).map N).sum = k • (S.map v).sum := fun k S N hN ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih,
        Multiset.map_map, succ_nsmul']
      exact congrArg (· + _) (congrArg Multiset.sum (Multiset.map_congr rfl hN))
  have h0g := hrepL f.natTrailingDegree Rg M fun b hb ↦ hM0L b (Multiset.mem_filter.mp hb).2
  have hf0' : ((Rf ×ˢ Multiset.replicate g.natTrailingDegree (0 : K)).map M).sum =
      g.natTrailingDegree • (Rf.map v).sum := by
    rw [← Multiset.map_swap_product (Multiset.replicate g.natTrailingDegree (0 : K)) Rf,
      Multiset.map_map]
    exact hrepL g.natTrailingDegree Rf (M ∘ Prod.swap)
      fun a ha ↦ hM0R a (Multiset.mem_filter.mp ha).2
  rw [h00, h0g, hf0']; abel

private theorem tropicalResultant_eq_split_formula
    (v : AddValuation K (WithTop ℝ)) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h0 : f.coeff 0 ≠ 0 ∨ g.coeff 0 ≠ 0) (hfs : f.Splits) (hgs : g.Splits) :
    f.tropicalResultant g v = g.natDegree • v f.leadingCoeff + f.natDegree • v g.leadingCoeff +
      ((f.roots ×ˢ g.roots).map (fun ij ↦ min (v ij.1) (v ij.2))).sum := by
  classical
  have hv0 : ∀ x : K, v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hnsmul_lc : ∀ (k : ℕ) {p : K[X]} (hp : p ≠ 0),
      k • v p.leadingCoeff = (((k : ℝ) * (v p.leadingCoeff).untop₀ : ℝ) : WithTop ℝ) := by
    intro k p hp; conv_lhs =>
      rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hp))]
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [tropicalResultant_of_ne_zero hf hg h0 v, hnsmul_lc g.natDegree hf, hnsmul_lc f.natDegree hg,
    sum_replicate_add_filter_sprod v h0 (fun ij ↦ min (v ij.1) (v ij.2))
      (fun _ _ ↦ by simp [v.map_zero]) (fun _ _ ↦ by simp [v.map_zero])]
  have hR_sum : ∀ {p : K[X]}, p.Splits → ((p.roots.filter (· ≠ 0)).map v).sum =
      (((p.newtonSlopes v).map Neg.neg).sum : WithTop ℝ) := fun hp ↦ by
    rw [newtonSlopes_eq_map_roots hv0 hp, Multiset.map_map, ← sum_coe_multiset, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ by
      simp [WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (Multiset.mem_filter.mp ha).2)])
  have hprod_sum : (((f.roots.filter (· ≠ 0)) ×ˢ (g.roots.filter (· ≠ 0))).map
      (fun ij ↦ min (v ij.1) (v ij.2))).sum =
      ((((f.newtonSlopes v ×ˢ g.newtonSlopes v).map (fun p ↦ min (-p.1) (-p.2))).sum : ℝ) :
        WithTop ℝ) := by
    rw [newtonSlopes_eq_map_roots hv0 hfs, newtonSlopes_eq_map_roots hv0 hgs,
      map_sprod_multiset, Multiset.map_map, ← sum_coe_multiset, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨a, b⟩ hp ↦ ?_)
    obtain ⟨ha, hb⟩ := Multiset.mem_product.mp hp
    have hva := (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (Multiset.mem_filter.mp ha).2)).symm
    have hvb := (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (Multiset.mem_filter.mp hb).2)).symm
    simp only [Function.comp_apply, Prod.map_apply, neg_neg]
    conv_lhs => rw [hva, hvb]
    rw [← WithTop.coe_min]
  rw [hR_sum hfs, hR_sum hgs, hprod_sum]
  simp only [← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]; congr 1; ring

private theorem exists_splits_mul_extension.{u} {F : Type u} [Field F]
    (v : AddValuation F (WithTop ℝ)) (f g : F[X]) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (φ : F →+* L) (w : AddValuation L (WithTop ℝ)),
      (∀ x, w (φ x) = v x) ∧ (f.map φ ≠ 0) ∧ (g.map φ ≠ 0) ∧
        (f.map φ).Splits ∧ (g.map φ).Splits := by
  classical
  let L := (f * g).SplittingField
  obtain ⟨w, hw⟩ := AddValuation.exists_extension_of_isAlgebraic (L := L) v
  let φ := algebraMap F L; have hfL : f.map φ ≠ 0 := Polynomial.map_ne_zero hf
  have hgL : g.map φ ≠ 0 := Polynomial.map_ne_zero hg
  have hsp : ((f * g).map φ).Splits := SplittingField.splits (f * g)
  rw [Polynomial.map_mul] at hsp; exact ⟨L, inferInstance, φ, w, hw, hfL, hgL,
    Splits.of_dvd hsp (mul_ne_zero hfL hgL) (dvd_mul_right _ _),
    Splits.of_dvd hsp (mul_ne_zero hfL hgL) (dvd_mul_left _ _)⟩

/-- **Universal tropical lower bound for resultants.** Over any field `K`,
`f.tropicalResultant g v ≤ v (f.resultant g)` for all nonzero `f, g ∈ K[X]`. -/
theorem tropicalResultant_le_addValuation_resultant (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) : f.tropicalResultant g v ≤ v (f.resultant g) := by
  obtain ⟨L, _, φ, w, hw, hfL, hgL, hfs, hgs⟩ := exists_splits_mul_extension v f g hf hg
  classical
  rw [← tropicalResultant_map φ hw, ← hw, ← resultant_map_of_natDegree_eq φ
    (natDegree_map_eq_of_injective φ.injective f) (natDegree_map_eq_of_injective φ.injective g)]
  by_cases h0 : (f.map φ).coeff 0 ≠ 0 ∨ (g.map φ).coeff 0 ≠ 0
  · rw [tropicalResultant_eq_split_formula w hfL hgL h0 hfs hgs,
      resultant_eq_leadingCoeff_pow_mul_prod_roots_sub hfL hgL hfs hgs,
      w.map_mul, w.map_mul, w.map_pow, w.map_pow, addValuation_multiset_prod, Multiset.map_map]
    exact add_le_add le_rfl (Multiset.sum_map_le_sum_map _ _ fun ij _ ↦ w.map_sub ij.1 ij.2)
  · push Not at h0
    have h0f : (0 : L) ∈ (f.map φ).roots := by
      rw [mem_roots hfL, IsRoot.def, ← coeff_zero_eq_eval_zero]; exact h0.1
    have h0g : (0 : L) ∈ (g.map φ).roots := by
      rw [mem_roots hgL, IsRoot.def, ← coeff_zero_eq_eval_zero]; exact h0.2
    have hmem0 : (0 : L) ∈ ((f.map φ).roots ×ˢ (g.map φ).roots).map (fun ij ↦ ij.1 - ij.2) :=
      Multiset.mem_map.mpr ⟨(0, 0), Multiset.mem_product.mpr ⟨h0f, h0g⟩, sub_self 0⟩
    rw [resultant_eq_leadingCoeff_pow_mul_prod_roots_sub hfL hgL hfs hgs,
      Multiset.prod_eq_zero hmem0, mul_zero, w.map_zero]; exact le_top

/-- **Disjoint-slope exactness for resultants.** If `f, g ∈ K[X]` are nonzero polynomials not both
vanishing at `0` with disjoint finite Newton slope multisets, then `f.resultant g ≠ 0` and
`v (f.resultant g) = f.tropicalResultant g v`. -/
theorem addValuation_resultant_eq_tropicalResultant_of_disjoint (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) (h0 : f.coeff 0 ≠ 0 ∨ g.coeff 0 ≠ 0)
    (hdisj : Disjoint (f.newtonSlopes v) (g.newtonSlopes v)) :
    f.resultant g ≠ 0 ∧ v (f.resultant g) = f.tropicalResultant g v := by
  obtain ⟨L, _, φ, w, hw, hfL, hgL, hfs, hgs⟩ := exists_splits_mul_extension v f g hf hg
  classical
  have h0L : (f.map φ).coeff 0 ≠ 0 ∨ (g.map φ).coeff 0 ≠ 0 := by simpa [coeff_map] using h0
  have hdisjL : Disjoint ((f.map φ).newtonSlopes w) ((g.map φ).newtonSlopes w) := by
    rwa [newtonSlopes_map f v φ hw, newtonSlopes_map g v φ hw]
  have hv_eq : v (f.resultant g) = f.tropicalResultant g v := by
    rw [← hw, ← resultant_map_of_natDegree_eq φ (natDegree_map_eq_of_injective φ.injective f)
      (natDegree_map_eq_of_injective φ.injective g), ← tropicalResultant_map φ hw,
      tropicalResultant_eq_split_formula w hfL hgL h0L hfs hgs,
      resultant_eq_leadingCoeff_pow_mul_prod_roots_sub hfL hgL hfs hgs,
      w.map_mul, w.map_mul, w.map_pow, w.map_pow, addValuation_multiset_prod, Multiset.map_map]
    refine congrArg (_ + ·) (congrArg Multiset.sum (Multiset.map_congr rfl fun ⟨a, b⟩ hij ↦ ?_))
    obtain ⟨ha_root, hb_root⟩ := Multiset.mem_product.mp hij; simp only [Function.comp_apply]
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 0 with rfl | hb0
      · have hf0' := (mem_roots hfL).mp ha_root; have hg0' := (mem_roots hgL).mp hb_root
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at hf0' hg0'
        exact (h0L.elim (· hf0') (· hg0')).elim
      · simp [w.map_zero]
    · rcases eq_or_ne b 0 with rfl | hb0; · simp [w.map_zero]
      have hw0 : ∀ x : L, w x = ⊤ → x = 0 := fun _ ↦ w.top_iff.mp
      have ha_mem := neg_untop₀_mem_newtonSlopes_of_isRoot hw0 hfL ha0 ((mem_roots hfL).mp ha_root)
      have hb_mem := neg_untop₀_mem_newtonSlopes_of_isRoot hw0 hgL hb0 ((mem_roots hgL).mp hb_root)
      have hval_ne : w a ≠ w b := fun heq ↦ Multiset.disjoint_left.mp hdisjL
        (by rwa [heq] at ha_mem) hb_mem
      rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rwa [w.map_neg]), w.map_neg]
  have hne_top : v (f.resultant g) ≠ ⊤ := by
    rw [hv_eq, tropicalResultant_of_ne_zero hf hg h0 v]; exact WithTop.coe_ne_top
  exact ⟨v.ne_top_iff.mp hne_top, hv_eq⟩

private theorem tropicalResultant_of_forall_mem_newtonSlopes_eq (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {m₁ m₂ : ℝ}
    (hm₁ : ∀ s ∈ f.newtonSlopes v, s = m₁) (hm₂ : ∀ s ∈ g.newtonSlopes v, s = m₂) :
    f.tropicalResultant g v =
      ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
        f.natDegree * g.natDegree * min (-m₁) (-m₂) : ℝ) : WithTop ℝ) := by
  have hv0 : ∀ x : K, v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hrep : ∀ {p : K[X]} (hp0 : p.coeff 0 ≠ 0) {m : ℝ}, (∀ s ∈ p.newtonSlopes v, s = m) →
      p.newtonSlopes v = Multiset.replicate p.natDegree m := fun {p} hp0 {m} hm ↦ by
    rw [← Nat.sub_zero p.natDegree, ← natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hp0,
      ← card_newtonSlopes p v hv0, Multiset.eq_replicate_card]; exact hm
  rw [tropicalResultant_of_coeff_zero_ne_zero hf0 hg0 v, hrep hf0 hm₁, hrep hg0 hm₂]
  have hcard : ((Multiset.replicate f.natDegree m₁ ×ˢ Multiset.replicate g.natDegree m₂).map
      (fun p : ℝ × ℝ ↦ min (-p.1) (-p.2))) =
      Multiset.replicate (f.natDegree * g.natDegree) (min (-m₁) (-m₂)) := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨ha_mem, hb_mem⟩ := Multiset.mem_product.mp hab
    rw [Multiset.eq_of_mem_replicate ha_mem, Multiset.eq_of_mem_replicate hb_mem]
  rw [hcard, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- **Pure-slope resultant lower bound.** If `f, g ∈ K[X]` have nonzero constant coefficients and
are pure of Newton slopes `m₁` and `m₂`, then `v (f.resultant g)` is at least
`deg g · v(lc f) + deg f · v(lc g) + deg f · deg g · min(-m₁, -m₂)`. -/
theorem le_addValuation_resultant_of_forall_mem_newtonSlopes_eq (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {m₁ m₂ : ℝ}
    (hm₁ : ∀ s ∈ f.newtonSlopes v, s = m₁) (hm₂ : ∀ s ∈ g.newtonSlopes v, s = m₂) :
    ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
      f.natDegree * g.natDegree * min (-m₁) (-m₂) : ℝ) : WithTop ℝ) ≤ v (f.resultant g) := by
  rw [← tropicalResultant_of_forall_mem_newtonSlopes_eq v hf0 hg0 hm₁ hm₂]
  exact tropicalResultant_le_addValuation_resultant v
    (fun h ↦ hf0 (by simp [h])) (fun h ↦ hg0 (by simp [h]))

/-- **Pure-slope resultant exactness.** If `f, g ∈ K[X]` have nonzero constant coefficients and are
pure of distinct Newton slopes `m₁ ≠ m₂`, then `f.resultant g ≠ 0` and `v (f.resultant g)` equals
`deg g · v(lc f) + deg f · v(lc g) + deg f · deg g · min(-m₁, -m₂)`. -/
theorem addValuation_resultant_eq_of_forall_mem_newtonSlopes_eq (v : AddValuation K (WithTop ℝ))
    {f g : K[X]} (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) {m₁ m₂ : ℝ}
    (hm₁ : ∀ s ∈ f.newtonSlopes v, s = m₁) (hm₂ : ∀ s ∈ g.newtonSlopes v, s = m₂) (hne : m₁ ≠ m₂) :
    f.resultant g ≠ 0 ∧ v (f.resultant g) =
      ((g.natDegree * (v f.leadingCoeff).untop₀ + f.natDegree * (v g.leadingCoeff).untop₀ +
        f.natDegree * g.natDegree * min (-m₁) (-m₂) : ℝ) : WithTop ℝ) := by
  have hdisj :=
    Multiset.disjoint_left.mpr fun {s} hsf hsg ↦ hne ((hm₁ s hsf).symm.trans (hm₂ s hsg))
  obtain ⟨hres_ne, hv_eq⟩ := addValuation_resultant_eq_tropicalResultant_of_disjoint v
    (fun h ↦ hf0 (by simp [h])) (fun h ↦ hg0 (by simp [h])) (Or.inl hf0) hdisj
  rw [tropicalResultant_of_forall_mem_newtonSlopes_eq v hf0 hg0 hm₁ hm₂] at hv_eq
  exact ⟨hres_ne, hv_eq⟩

end TropicalResultant
section DiscriminantValuation

variable {K : Type*} [Field K]

private theorem sum_Ioi_const_fin {n : ℕ} (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * c j = ∑ j : Fin n, 2 * (j : ℝ) * c j := by
  have hite : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * c j =
      ∑ j : Fin n, if i < j then 2 * c j else 0 := fun i ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hite' : (∑ x : Fin n, if x < j then 2 * c j else 0) = ∑ x ∈ Finset.Iio j, 2 * c j := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hite', Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]; ring

private theorem le_addValuation_discr_of_newtonSlopes_splits
    (v : AddValuation K (WithTop ℝ)) {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    (hfs : f.Splits) : (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
      ∑ j : Fin ((f.newtonSlopes v).sort (· ≤ ·)).length,
        2 * (j : ℝ) * -(((f.newtonSlopes v).sort (· ≤ ·)).get j) : ℝ) : WithTop ℝ) ≤ v f.discr := by
  classical
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hdeg_self : (f.map (algebraMap K K)).natDegree = Fintype.card (Fin f.natDegree) := by simp
  obtain ⟨r₀, hr₀⟩ := (exists_isRootEnumeration_iff_splits hdeg_self).mpr (by simpa using hfs)
  let σ := Tuple.sort (fun i : Fin f.natDegree ↦ -(v (r₀ i)).untop₀)
  let r : Fin f.natDegree → K := r₀ ∘ σ
  have hr : IsRootEnumeration f r := (isRootEnumeration_comp_equiv_iff σ).mpr hr₀
  have hmono : Monotone (fun i : Fin f.natDegree ↦ -(v (r i)).untop₀) :=
    Tuple.monotone_sort (fun i : Fin f.natDegree ↦ -(v (r₀ i)).untop₀)
  have hroots_eq : f.roots = Finset.univ.val.map r := by
    simpa [Algebra.algebraMap_self, Polynomial.map_id] using isRootEnumeration_iff.mp hr
  have hr_ne_zero : ∀ i : Fin f.natDegree, r i ≠ 0 := fun i hi ↦ hf0 <| by
    have hmem : (0 : K) ∈ f.roots := by
      rw [hroots_eq, hi.symm]; exact Multiset.mem_map_of_mem r (Finset.mem_univ_val i)
    rwa [mem_roots hf, IsRoot.def, ← coeff_zero_eq_eval_zero] at hmem
  have hslopes_eq : f.newtonSlopes v = Finset.univ.val.map (fun i ↦ -(v (r i)).untop₀) := by
    rw [newtonSlopes_eq_map_roots (fun _ ↦ v.top_iff.mp) hfs, hroots_eq]
    have hfilt : (Finset.univ.val.map r).filter (· ≠ 0) = Finset.univ.val.map r := by
      rw [Multiset.filter_eq_self]
      rintro a ha; obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha; exact hr_ne_zero i
    rw [hfilt, Multiset.map_map]; rfl
  have hlist_eq : List.ofFn (fun i : Fin f.natDegree ↦ -(v (r i)).untop₀) =
      (f.newtonSlopes v).sort (· ≤ ·) :=
    (show List.Perm _ _ by rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hslopes_eq,
      Fin.univ_val_map]).eq_of_pairwise' hmono.sortedLE_ofFn.pairwise (Multiset.pairwise_sort _ _)
  have hlen : ((f.newtonSlopes v).sort (· ≤ ·)).length = f.natDegree :=
    hlist_eq ▸ List.length_ofFn
  have hsum_eq : ∑ j : Fin ((f.newtonSlopes v).sort (· ≤ ·)).length,
      2 * (j : ℝ) * -(((f.newtonSlopes v).sort (· ≤ ·)).get j) =
      ∑ j : Fin f.natDegree, 2 * (j : ℝ) * (v (r j)).untop₀ := by
    refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun j _ ↦ ?_
    have h1 : ((List.ofFn (fun i : Fin f.natDegree ↦ -(v (r i)).untop₀))[j.val]'(by
        rw [List.length_ofFn]; exact (finCongr hlen j).isLt)) =
        -(v (r (finCongr hlen j))).untop₀ := List.getElem_ofFn _
    rw [List.get_eq_getElem, show ((f.newtonSlopes v).sort (· ≤ ·))[j.val] =
      -(v (r (finCongr hlen j))).untop₀ by simpa only [hlist_eq] using h1, neg_neg]; simp [finCongr]
  have hdiscr := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hdiscr
  rw [hsum_eq, hdiscr, v.map_mul, v.map_pow, AddValuation.map_prod]
  have hlc_val : (2 * f.natDegree - 2) • v f.leadingCoeff =
      (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ : ℝ) : WithTop ℝ) := by
    conv_lhs =>
      rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hf))]
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [hlc_val, ← sum_Ioi_const_fin, WithTop.coe_add, WithTop.coe_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [AddValuation.map_prod, WithTop.coe_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hvj_le := neg_le_neg_iff.mp (hmono (Finset.mem_Ioi.mp hj).le)
  have hri := (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hr_ne_zero i))).symm
  have hrj := (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hr_ne_zero j))).symm
  have hmin : ((v (r j)).untop₀ : WithTop ℝ) ≤ min (v (r i)) (v (r j)) := by
    rw [hri, hrj, le_min_iff, WithTop.coe_le_coe]; exact ⟨hvj_le, le_rfl⟩
  have hsub := hmin.trans (v.map_sub (r i) (r j))
  rw [v.map_pow, two_smul, show ((2 * (v (r j)).untop₀ : ℝ) : WithTop ℝ) =
    ((v (r j)).untop₀ : WithTop ℝ) + ((v (r j)).untop₀ : WithTop ℝ) by
      rw [← WithTop.coe_add, two_mul]]
  exact add_le_add hsub hsub

/-- **Sorted-slope discriminant lower bound.** For `f ∈ K[X]` with `2 ≤ f.natDegree` and
`f.coeff 0 ≠ 0`, sorting `f.newtonSlopes v` as `λ_0 ≤ ⋯ ≤ λ_{d-1}` yields
`(2 d - 2) v(lc f) + ∑_{j=0}^{d-1} 2 j (-λ_j) ≤ v(f.discr)`. -/
theorem le_addValuation_discr_of_newtonSlopes (v : AddValuation K (WithTop ℝ))
    {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0) :
    (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
      ∑ j : Fin ((f.newtonSlopes v).sort (· ≤ ·)).length,
        2 * (j : ℝ) * -(((f.newtonSlopes v).sort (· ≤ ·)).get j) : ℝ) : WithTop ℝ) ≤ v f.discr := by
  classical
  obtain ⟨w, hw⟩ := AddValuation.exists_extension_of_isAlgebraic (L := f.SplittingField) v
  let φ := algebraMap K f.SplittingField
  have hdeg_map := natDegree_map_eq_of_injective φ.injective f
  have hf0L : (f.map φ).coeff 0 ≠ 0 := by simpa [coeff_map] using hf0
  have hbound :=
    le_addValuation_discr_of_newtonSlopes_splits w (hdeg_map ▸ hd) hf0L (SplittingField.splits f)
  rwa [hdeg_map, leadingCoeff_map_of_injective φ.injective f, hw, newtonSlopes_map f v φ hw,
    discr_map_of_natDegree_eq φ hdeg_map, hw] at hbound

/-- **Pure-slope discriminant lower bound.** If `f ∈ K[X]` satisfies `2 ≤ f.natDegree`,
`f.coeff 0 ≠ 0`, and every finite slope in `f.newtonSlopes v` equals `m`, then
`(2 d - 2) v(lc f) + d (d - 1) (-m) ≤ v(f.discr)`. -/
theorem le_addValuation_discr_of_forall_mem_newtonSlopes_eq (v : AddValuation K (WithTop ℝ))
    {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0) {m : ℝ}
    (hm : ∀ s ∈ f.newtonSlopes v, s = m) :
    (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
      f.natDegree * (f.natDegree - 1 : ℕ) * (-m) : ℝ) : WithTop ℝ) ≤ v f.discr := by
  have hlen : ((f.newtonSlopes v).sort (· ≤ ·)).length = f.natDegree := by
    rw [Multiset.length_sort, card_newtonSlopes f v (fun _ ↦ v.top_iff.mp),
      natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0, Nat.sub_zero]
  have hsum : ∑ j : Fin ((f.newtonSlopes v).sort (· ≤ ·)).length,
      2 * (j : ℝ) * -(((f.newtonSlopes v).sort (· ≤ ·)).get j) =
      f.natDegree * (f.natDegree - 1 : ℕ) * (-m) := by
    have hsum_fin : ∑ j : Fin ((f.newtonSlopes v).sort (· ≤ ·)).length,
        2 * (j : ℝ) * -(((f.newtonSlopes v).sort (· ≤ ·)).get j) =
        ∑ j : Fin f.natDegree, 2 * (j : ℝ) * (-m) :=
      Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun j _ ↦ by
        rw [hm _ ((Multiset.mem_sort (· ≤ ·)).mp (List.get_mem _ _))]; simp [finCongr]
    rw [hsum_fin, ← sum_Ioi_const_fin (fun _ ↦ -m)]
    have hcard : ∑ i : Fin f.natDegree, ∑ _j ∈ Finset.Ioi i, 2 * (-m) =
        ((∑ i : Fin f.natDegree, (Finset.Ioi i).card : ℕ) : ℝ) * (2 * (-m)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
    have htri : ∑ i : Fin f.natDegree, (Finset.Ioi i).card =
        f.natDegree * (f.natDegree - 1) / 2 := by
      simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ f.natDegree - 1 - i]
      rw [Finset.sum_range_reflect (fun i ↦ i) f.natDegree, Finset.sum_range_id]
    obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self f.natDegree).two_dvd
    rw [hcard, htri, ht, Nat.mul_div_cancel_left _ two_pos]
    have ht_cast : (2 : ℝ) * t = (f.natDegree : ℝ) * (f.natDegree - 1 : ℕ) := by
      exact_mod_cast ht.symm
    calc (t : ℝ) * (2 * (-m)) = ((2 : ℝ) * t) * (-m) := by ring
      _ = (f.natDegree : ℝ) * (f.natDegree - 1 : ℕ) * (-m) := by rw [ht_cast]
  rw [← hsum]; exact le_addValuation_discr_of_newtonSlopes v hd hf0

private theorem addValuation_discr_eq_of_forall_mem_newtonSlopes_eq_splits
    (v : AddValuation K (WithTop ℝ)) {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    {m : ℝ} (hm : ∀ s ∈ f.newtonSlopes v, s = m) (hd_ne : (f.natDegree : K) ≠ 0)
    (hdom : ∀ j, 1 ≤ j → j < f.natDegree →
      (((v f.leadingCoeff).untop₀ + (v (f.natDegree : K)).untop₀ -
        (f.natDegree - j : ℝ) * m : ℝ) : WithTop ℝ) < v ((j : K) * f.coeff j))
    (hfs : f.Splits) :
    f.discr ≠ 0 ∧ v f.discr = (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
        f.natDegree * (v (f.natDegree : K)).untop₀ +
        f.natDegree * (f.natDegree - 1 : ℕ) * (-m) : ℝ) : WithTop ℝ) := by
  classical
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h]); obtain ⟨rlc, hrlc⟩ :=
    WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hf))
  obtain ⟨rd_deg, hrd_deg⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hd_ne)
  have hrlc_u : (v f.leadingCoeff).untop₀ = rlc := by rw [← hrlc, WithTop.untop₀_coe]
  have hrd_u : (v (f.natDegree : K)).untop₀ = rd_deg := by rw [← hrd_deg, WithTop.untop₀_coe]
  set M : ℝ := rlc + rd_deg + (f.natDegree - 1 : ℕ) * (-m)
  have heval_val : ∀ α ∈ f.roots, v (f.derivative.eval α) = (M : WithTop ℝ) := fun α hα ↦ by
    have hα_root := (mem_roots hf).mp hα
    have hα0 : α ≠ 0 := fun h0 ↦ hf0 (by rwa [h0, IsRoot.def, ← coeff_zero_eq_eval_zero] at hα_root)
    have hvα : v α = ((-m : ℝ) : WithTop ℝ) := by
      have hmem := neg_untop₀_mem_newtonSlopes_of_isRoot (fun _ ↦ v.top_iff.mp) hf hα0 hα_root
      rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hα0), ← hm _ hmem, neg_neg]
    have hexpand : f.derivative.eval α =
        (f.natDegree : K) * f.leadingCoeff * α ^ (f.natDegree - 1) +
        ∑ i ∈ Finset.range (f.natDegree - 1), ((i + 1 : ℕ) : K) * f.coeff (i + 1) * α ^ i := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_derivative_le f)),
        Finset.sum_range_succ, add_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ by
        rw [coeff_derivative, mul_comm (f.coeff (i + 1))]; norm_cast)
      have hsub_add : f.natDegree - 1 + 1 = f.natDegree := by omega
      rw [coeff_derivative, hsub_add, coeff_natDegree, ← Nat.cast_add_one, hsub_add,
        mul_comm f.leadingCoeff]
    have hlead_val : v ((f.natDegree : K) * f.leadingCoeff * α ^ (f.natDegree - 1)) =
        (M : WithTop ℝ) := by
      rw [v.map_mul, v.map_mul, v.map_pow, hvα, ← hrd_deg, ← hrlc,
        ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, ← WithTop.coe_add]
      dsimp only [M]; congr 1; ring
    rw [hexpand, v.map_add_eq_of_lt_left, hlead_val]; rw [hlead_val]
    refine v.map_lt_sum WithTop.coe_ne_top fun i hi ↦ ?_
    have hdom_i := hdom (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
    rw [hrlc_u, hrd_u] at hdom_i; rw [v.map_mul, v.map_pow, hvα, ← WithTop.coe_nsmul, nsmul_eq_mul]
    cases hvi : v (((i + 1 : ℕ) : K) * f.coeff (i + 1)) with
    | top => rw [top_add]; exact WithTop.coe_lt_top _
    | coe ri =>
      rw [hvi] at hdom_i; rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      have hdom_r := WithTop.coe_lt_coe.mp hdom_i; dsimp only [M]
      rw [Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one]; push_cast at hdom_r; linarith
  have hprod_val : v ((f.roots.map f.derivative.eval).prod) =
      ((f.natDegree * M : ℝ) : WithTop ℝ) := by
    have hmap_val : ((f.roots.map f.derivative.eval).map v) =
        Multiset.replicate f.natDegree (M : WithTop ℝ) :=
      Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map, Multiset.card_map,
        hfs.natDegree_eq_card_roots], fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy; exact heval_val α hα⟩
    rw [addValuation_multiset_prod, hmap_val, Multiset.sum_replicate, ← WithTop.coe_nsmul,
      nsmul_eq_mul]
  have hv_rhs : (rlc : WithTop ℝ) + v f.discr =
      (((f.natDegree - 1 : ℕ) * rlc + f.natDegree * M : ℝ) : WithTop ℝ) := by
    calc (rlc : WithTop ℝ) + v f.discr
        = v (f.resultant f.derivative f.natDegree (f.natDegree - 1)) := by
            rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega : 0 < f.natDegree)),
              v.map_mul, v.map_mul, AddValuation.map_neg_one_pow, zero_add, ← hrlc]
      _ = (((f.natDegree - 1 : ℕ) * rlc + f.natDegree * M : ℝ) : WithTop ℝ) := by
            rw [resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
              (natDegree_derivative_le f) hfs, v.map_mul, v.map_pow, hprod_val, ← hrlc,
              ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
  have hdiscr_ne_top : v f.discr ≠ ⊤ := fun htop ↦
    WithTop.top_ne_coe (by rwa [htop, add_top] at hv_rhs)
  obtain ⟨rdisc, hrdisc⟩ := WithTop.ne_top_iff_exists.mp hdiscr_ne_top
  refine ⟨v.ne_top_iff.mp hdiscr_ne_top, ?_⟩
  rw [← hrdisc, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv_rhs
  rw [← hrdisc, hrlc_u, hrd_u, WithTop.coe_eq_coe]; dsimp only [M] at hv_rhs
  rw [Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one] at hv_rhs ⊢
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * f.natDegree)]; push_cast; linarith

/-- **Swan-Eisenstein discriminant valuation formula (slope form).** If `f ∈ K[X]` has degree
`d ≥ 2`, `f.coeff 0 ≠ 0`, `(d : K) ≠ 0`, pure Newton slope `m`, and strict derivative dominance
`v(lc f) + v(d) - (d - j) m < v(j · f_j)` for `1 ≤ j < d`, then `f.discr ≠ 0` and
`v(f.discr) = (2 d - 2) v(lc f) + d v(d) + d (d - 1) (-m)`. -/
theorem addValuation_discr_eq_of_forall_mem_newtonSlopes_eq (v : AddValuation K (WithTop ℝ))
    {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0) {m : ℝ}
    (hm : ∀ s ∈ f.newtonSlopes v, s = m) (hd_ne : (f.natDegree : K) ≠ 0)
    (hdom : ∀ j, 1 ≤ j → j < f.natDegree →
      (((v f.leadingCoeff).untop₀ + (v (f.natDegree : K)).untop₀ -
        (f.natDegree - j : ℝ) * m : ℝ) : WithTop ℝ) < v ((j : K) * f.coeff j)) :
    f.discr ≠ 0 ∧ v f.discr = (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
        f.natDegree * (v (f.natDegree : K)).untop₀ +
        f.natDegree * (f.natDegree - 1 : ℕ) * (-m) : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨w, hw⟩ := AddValuation.exists_extension_of_isAlgebraic (L := f.SplittingField) v
  let φ := algebraMap K f.SplittingField
  have hdeg_map := natDegree_map_eq_of_injective φ.injective f
  have hlc_map := leadingCoeff_map_of_injective φ.injective f
  have hd_cast := (map_natCast φ f.natDegree).symm
  have hmL : ∀ s ∈ (f.map φ).newtonSlopes w, s = m := by rw [newtonSlopes_map f v φ hw]; exact hm
  have hd_neL : (((f.map φ).natDegree : ℕ) : f.SplittingField) ≠ 0 := fun h0 ↦ hd_ne <| by
    rw [hdeg_map, hd_cast] at h0; exact φ.injective (h0.trans φ.map_zero.symm)
  have hdomL : ∀ j, 1 ≤ j → j < (f.map φ).natDegree →
      (((w (f.map φ).leadingCoeff).untop₀ + (w ((f.map φ).natDegree : f.SplittingField)).untop₀ -
        ((f.map φ).natDegree - j : ℝ) * m : ℝ) : WithTop ℝ) <
        w ((j : f.SplittingField) * (f.map φ).coeff j) := fun j hj1 hjd ↦ by
    rw [hdeg_map] at hjd ⊢; rw [hlc_map, hd_cast, show (j : f.SplittingField) * (f.map φ).coeff j =
      φ ((j : K) * f.coeff j) by simp [coeff_map], hw, hw, hw]; exact hdom j hj1 hjd
  obtain ⟨hdiscrL_ne, hvL_eq⟩ := addValuation_discr_eq_of_forall_mem_newtonSlopes_eq_splits w
    (hdeg_map ▸ hd) (by simpa [coeff_map] using hf0) hmL hd_neL hdomL (SplittingField.splits f)
  have hdiscr_map := discr_map_of_natDegree_eq φ hdeg_map
  rw [hdiscr_map, hw, hdeg_map, hlc_map, hd_cast, hw, hw] at hvL_eq
  exact ⟨fun h0 ↦ hdiscrL_ne (by rw [hdiscr_map, h0, _root_.map_zero]), hvL_eq⟩

/-- **Swan-Eisenstein discriminant valuation formula (endpoint form).** Under the hypotheses of
`Polynomial.addValuation_discr_eq_of_forall_mem_newtonSlopes_eq`, the valuation of `f.discr`
equals `(d - 1) v(lc f) + (d - 1) v(f_0) + d v(d)`. -/
theorem addValuation_discr_eq_coeff_zero_of_forall_mem_newtonSlopes_eq
    (v : AddValuation K (WithTop ℝ)) {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    {m : ℝ} (hm : ∀ s ∈ f.newtonSlopes v, s = m) (hd_ne : (f.natDegree : K) ≠ 0)
    (hdom : ∀ j, 1 ≤ j → j < f.natDegree →
      (((v f.leadingCoeff).untop₀ + (v (f.natDegree : K)).untop₀ -
        (f.natDegree - j : ℝ) * m : ℝ) : WithTop ℝ) < v ((j : K) * f.coeff j)) :
    v f.discr = (((f.natDegree - 1 : ℕ) * (v f.leadingCoeff).untop₀ +
        (f.natDegree - 1 : ℕ) * (v (f.coeff 0)).untop₀ +
        f.natDegree * (v (f.natDegree : K)).untop₀ : ℝ) : WithTop ℝ) := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have ha := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0
  obtain ⟨hlead_eq, -⟩ := (forall_mem_newtonSlopes_eq_iff
    (v.ne_top_iff.mpr (Polynomial.trailingCoeff_ne_zero.mpr hf))
    (v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hf))).mp hm
  rw [ha, Nat.cast_zero, sub_zero, trailingCoeff, ha] at hlead_eq
  obtain ⟨-, hv_eq⟩ := addValuation_discr_eq_of_forall_mem_newtonSlopes_eq v hd hf0 hm hd_ne hdom
  rw [hv_eq, WithTop.coe_eq_coe, Nat.cast_sub (by omega : 2 ≤ 2 * f.natDegree),
    Nat.cast_sub (by omega : 1 ≤ f.natDegree), hlead_eq]; push_cast; ring

/-- **Tame coprime-slope discriminant valuation formula.** For integer-valued `v` on `Kˣ` and
`f ∈ K[X]` of degree `d ≥ 2` with `v (d : K) = 0`, `f.coeff 0 ≠ 0`, and pure slope `-r / d`
(`gcd(|r|, d) = 1`), `f.discr ≠ 0` and `v(f.discr) = (2 d - 2) v(lc f) + (d - 1) r`. -/
theorem addValuation_discr_eq_of_coprime_newtonSlopes (v : AddValuation K (WithTop ℝ))
    (hint : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : K[X]} (hd : 2 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0) (hdeg_val : v (f.natDegree : K) = 0)
    {r : ℤ} (hcop : r.natAbs.Coprime f.natDegree)
    (hm : ∀ s ∈ f.newtonSlopes v, s = -(r : ℝ) / f.natDegree) :
    f.discr ≠ 0 ∧ v f.discr = (((2 * f.natDegree - 2 : ℕ) * (v f.leadingCoeff).untop₀ +
        (f.natDegree - 1 : ℕ) * (r : ℝ) : ℝ) : WithTop ℝ) := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h]); have hd_ne : (f.natDegree : K) ≠ 0 := fun h0 ↦
    WithTop.top_ne_zero (by rwa [h0, v.map_zero] at hdeg_val)
  have ha := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hf0
  obtain ⟨hlead_eq, hcoeff_le⟩ := (forall_mem_newtonSlopes_eq_iff
    (v.ne_top_iff.mpr (Polynomial.trailingCoeff_ne_zero.mpr hf))
    (v.ne_top_iff.mpr (leadingCoeff_ne_zero.mpr hf))).mp hm
  rw [ha, Nat.cast_zero, sub_zero] at hlead_eq; have hdom : ∀ j, 1 ≤ j → j < f.natDegree →
      (((v f.leadingCoeff).untop₀ + (v (f.natDegree : K)).untop₀ -
        (f.natDegree - j : ℝ) * (-(r : ℝ) / f.natDegree) : ℝ) : WithTop ℝ) <
        v ((j : K) * f.coeff j) := fun j hj1 hjd ↦ by
    have hj_le := hcoeff_le j; rw [ha, Nat.cast_zero, sub_zero] at hj_le
    have hv_mul : v (f.coeff j) ≤ v ((j : K) * f.coeff j) := by
      have hnat : ∀ (k : ℕ) (x : K), v x ≤ v ((k : K) * x) := fun k x ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, add_mul, one_mul]; exact v.map_le_add ih le_rfl
      exact hnat j (f.coeff j)
    have hle_total : (((v f.leadingCoeff).untop₀ + (v (f.natDegree : K)).untop₀ -
        (f.natDegree - j : ℝ) * (-(r : ℝ) / f.natDegree) : ℝ) : WithTop ℝ) ≤
        v ((j : K) * f.coeff j) :=
      (by rw [hdeg_val, WithTop.untop₀_zero, add_zero, hlead_eq, WithTop.coe_le_coe]; linarith
        : _ ≤ _).trans (hj_le.trans hv_mul)
    refine lt_of_le_of_ne hle_total fun heq ↦ ?_
    obtain ⟨z, hz⟩ := hint ((j : K) * f.coeff j)
      fun h0 ↦ WithTop.coe_ne_top (by rwa [h0, v.map_zero] at heq)
    obtain ⟨nlc, hnlc⟩ := hint f.leadingCoeff (leadingCoeff_ne_zero.mpr hf)
    rw [hz, hnlc, hdeg_val, WithTop.untop₀_coe, WithTop.untop₀_zero, add_zero,
      WithTop.coe_eq_coe] at heq
    have hd_pos : (0 : ℝ) < f.natDegree := by exact_mod_cast (show 0 < f.natDegree by omega)
    have hq : ((z - nlc : ℤ) * (f.natDegree : ℤ) : ℝ) = ((f.natDegree - j : ℕ) : ℤ) * r := by
      push_cast [Nat.cast_sub hjd.le]; have heq' := congrArg (· * (f.natDegree : ℝ)) heq
      field_simp [hd_pos.ne'] at heq'; linarith
    have hz_eq : (z - nlc) * (f.natDegree : ℤ) = ((f.natDegree - j : ℕ) : ℤ) * r := by
      exact_mod_cast hq
    have hdvd_mul : f.natDegree ∣ (f.natDegree - j) * r.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr
        (⟨z - nlc, by linarith⟩ : (f.natDegree : ℤ) ∣ ((f.natDegree - j : ℕ) : ℤ) * r)
    have hle_d := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hdvd_mul); omega
  obtain ⟨hdiscr_ne, hv_eq⟩ :=
    addValuation_discr_eq_of_forall_mem_newtonSlopes_eq v hd hf0 hm hd_ne hdom
  refine ⟨hdiscr_ne, hv_eq.trans ?_⟩
  rw [hdeg_val, WithTop.untop₀_zero, WithTop.coe_eq_coe]
  have hd_pos : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast (show f.natDegree ≠ 0 by omega)
  field_simp [hd_pos]; ring

/-- **Tame Eisenstein discriminant valuation formula.** Over a field `K` with an integer-valued
additive valuation `v`, any monic Eisenstein polynomial `f ∈ K[X]` of degree `d ≥ 2` satisfying
`v (d : K) = 0` has `f.discr ≠ 0` and `v f.discr = d - 1`. -/
theorem addValuation_discr_of_eisenstein (v : AddValuation K (WithTop ℝ))
    (hint : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : K[X]} (hd : 2 ≤ f.natDegree) (hmon : f.Monic) (h0 : v (f.coeff 0) = 1)
    (hmem : ∀ n, 0 < n → n < f.natDegree → 1 ≤ v (f.coeff n))
    (hdeg_val : v (f.natDegree : K) = 0) :
    f.discr ≠ 0 ∧ v f.discr = ((f.natDegree - 1 : ℕ) : WithTop ℝ) := by
  have hlead : v f.leadingCoeff = 0 := by rw [hmon.leadingCoeff, v.map_one]
  have hc0 : f.coeff 0 ≠ 0 := fun h ↦ by simp [h] at h0
  have hslopes := newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem
  have hm : ∀ s ∈ f.newtonSlopes v, s = -((1 : ℤ) : ℝ) / f.natDegree := fun s hs ↦ by
    rw [hslopes] at hs; rw [Multiset.eq_of_mem_replicate hs]; push_cast; ring
  obtain ⟨hdiscr_ne, hv_eq⟩ := addValuation_discr_eq_of_coprime_newtonSlopes v hint hd hc0
    hdeg_val (r := 1) (by simp) hm
  exact ⟨hdiscr_ne, hv_eq.trans (by rw [hlead, WithTop.untop₀_zero]; simp)⟩

end DiscriminantValuation
section PadicWitnesses

private theorem X_sq_sub_C_basic {R : Type*} [Field R] (c : R) :
    (X ^ 2 - C c).Monic ∧ (X ^ 2 - C c).natDegree = 2 ∧
      (X ^ 2 - C c).coeff 0 = -c ∧ (X ^ 2 - C c).coeff 1 = 0 :=
  ⟨monic_X_pow_sub_C c (by decide), natDegree_X_pow_sub_C (n := 2) c,
    by rw [coeff_sub, coeff_X_pow, ite_eq_right (by decide), coeff_C_zero, zero_sub],
    by rw [coeff_sub, coeff_X_pow, ite_eq_right (by decide),
      coeff_C_of_ne_zero one_ne_zero, sub_zero]⟩

/-- Disjoint-slope resultant exactness on `f = X - C p` (slope `-1`) and irreducible
`g = X ^ 2 - C (p ^ 3)` (slope `-3 / 2` on `ℚ_[p]`): `padicRealValuation p (f.resultant g) = 2`. -/
theorem padicRealValuation_resultant_X_sub_C_X_sq_sub_C_pow_three (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ 2 - C ((p : ℚ_[p]) ^ 3)) ∧
      padicRealValuation p ((X - C (p : ℚ_[p])).resultant (X ^ 2 - C ((p : ℚ_[p]) ^ 3))) = 2 := by
  set v := padicRealValuation p; set f : ℚ_[p][X] := X - C (p : ℚ_[p])
  set g : ℚ_[p][X] := X ^ 2 - C ((p : ℚ_[p]) ^ 3)
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hg_mon, hg_deg, hg0_eq, hgc1⟩ := X_sq_sub_C_basic ((p : ℚ_[p]) ^ 3)
  have hf_mon : f.Monic := monic_X_sub_C _; have hf0 : f.coeff 0 ≠ 0 := by simp [f, hp0]
  have hg0 : g.coeff 0 ≠ 0 := by rw [hg0_eq, neg_ne_zero]; exact pow_ne_zero 3 hp0
  have hvf_slopes : f.newtonSlopes v = {-1} := by
    rw [newtonSlopes_X_sub_C v (by rw [padicRealValuation_p]; exact WithTop.one_ne_top),
      padicRealValuation_p, WithTop.untop₀_one]
  have hvg0 : v (g.coeff 0) = 3 := by
    rw [hg0_eq, v.map_neg, v.map_pow, padicRealValuation_p]; norm_num
  have hvg_lead : v g.leadingCoeff = 0 := by rw [hg_mon.leadingCoeff, v.map_one]
  have hg_tr := natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (p := g)
    (by rwa [constantCoeff_apply])
  have hvg_trail : v g.trailingCoeff = 3 := by rw [trailingCoeff, hg_tr, hvg0]
  have hgm : ∀ s ∈ g.newtonSlopes v, s = -(3 : ℝ) / 2 := by
    refine (forall_mem_newtonSlopes_eq_iff (by rw [hvg_trail]; exact WithTop.coe_ne_top)
      (by rw [hvg_lead]; exact WithTop.zero_ne_top)).mpr ⟨?_, fun n ↦ ?_⟩
    · rw [hvg_lead, hvg_trail, hg_deg, hg_tr]; norm_num
    · rw [hvg_trail, hg_tr]; rcases n with _ | _ | _ | n
      · rw [hvg0]; norm_num
      · rw [hgc1, v.map_zero]; exact le_top
      · change _ ≤ v (g.coeff 2); rw [show g.coeff 2 = g.leadingCoeff by
          rw [← coeff_natDegree, hg_deg], hvg_lead]; norm_num
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hg_deg]; omega), v.map_zero]; exact le_top
  have hgirr : Irreducible g := irreducible_of_forall_mem_newtonSlopes_eq_div
    (fun _ hx ↦ exists_int_padicRealValuation hx) hg0 (by rw [hg_deg]; omega) (a := -3)
    (by rw [hg_deg]; decide) fun s hs ↦ by rw [hgm s hs, hg_deg]; norm_num
  have hdisj : Disjoint (f.newtonSlopes v) (g.newtonSlopes v) :=
    Multiset.disjoint_left.mpr fun {s} hsf hsg ↦ by
      rw [hvf_slopes] at hsf; have := Multiset.mem_singleton.mp hsf; have := hgm s hsg; linarith
  obtain ⟨-, hv_res⟩ := addValuation_resultant_eq_tropicalResultant_of_disjoint v
    hf_mon.ne_zero hg_mon.ne_zero (Or.inl hf0) hdisj
  refine ⟨hgirr, hv_res.trans ?_⟩
  rw [tropicalResultant_of_forall_mem_newtonSlopes_eq v hf0 hg0
      (fun s hs ↦ by rw [hvf_slopes] at hs; exact Multiset.mem_singleton.mp hs) hgm,
    natDegree_X_sub_C, hg_deg, hf_mon.leadingCoeff, hg_mon.leadingCoeff, v.map_one,
    WithTop.untop₀_zero]; norm_num

/-- Sharpness witness showing slope disjointness is required for equality in
`tropicalResultant_le_addValuation_resultant`: for `f = X - 1` and `g = X - C (1 + p)` over
`ℚ_[p]`, both have slope `0` and `f.tropicalResultant g v = 0 < 1 = v (f.resultant g)`. -/
theorem tropicalResultant_lt_padicRealValuation_resultant_same_slope (p : ℕ) [Fact p.Prime] :
    (X - 1 : ℚ_[p][X]).tropicalResultant (X - C (1 + (p : ℚ_[p]))) (padicRealValuation p) = 0 ∧
      padicRealValuation p ((X - 1 : ℚ_[p][X]).resultant (X - C (1 + (p : ℚ_[p])))) = 1 := by
  set v := padicRealValuation p; have hf1 : X - (1 : ℚ_[p][X]) = X - C (1 : ℚ_[p]) := by simp
  have hv1p : v (1 + (p : ℚ_[p])) = 0 := by
    rw [v.map_add_eq_of_lt_left (by rw [v.map_one, padicRealValuation_p]; exact zero_lt_one),
      v.map_one]
  have h0_slopes : ∀ {c : ℚ_[p]}, v c = 0 → (X - C c).newtonSlopes v = {0} := fun hc ↦ by
    rw [newtonSlopes_X_sub_C v (by rw [hc]; exact WithTop.zero_ne_top), hc, WithTop.untop₀_zero,
      neg_zero]
  have hf0 : (X - C (1 : ℚ_[p])).coeff 0 ≠ 0 := by simp
  have hg0 : (X - C (1 + (p : ℚ_[p]))).coeff 0 ≠ 0 := fun h ↦ by
    have hneg : -(1 + (p : ℚ_[p])) = 0 := by simpa [coeff_sub, coeff_X, coeff_C_zero] using h
    rw [neg_eq_zero.mp hneg, v.map_zero] at hv1p; exact WithTop.top_ne_zero hv1p
  refine ⟨?_, ?_⟩
  · rw [hf1, tropicalResultant_of_coeff_zero_ne_zero hf0 hg0 v,
      (monic_X_sub_C (1 : ℚ_[p])).leadingCoeff, (monic_X_sub_C (1 + (p : ℚ_[p]))).leadingCoeff,
      v.map_one, WithTop.untop₀_zero, h0_slopes v.map_one, h0_slopes hv1p,
      Multiset.product_singleton, Multiset.map_singleton, Multiset.sum_singleton]; norm_num
  · have hres : (X - 1 : ℚ_[p][X]).resultant (X - C (1 + (p : ℚ_[p]))) = -(p : ℚ_[p]) := by
      rw [hf1, Polynomial.resultant]
      change (X - C (1 : ℚ_[p])).resultant (X - C (1 + (p : ℚ_[p])))
          (X - C (1 : ℚ_[p])).natDegree (X - C (1 + (p : ℚ_[p]))).natDegree = -(p : ℚ_[p])
      rw [natDegree_X_sub_C, natDegree_X_sub_C,
        resultant_X_sub_C_left (X - C (1 + (p : ℚ_[p]))) 1 (1 : ℚ_[p]) (natDegree_X_sub_C _).le]
      simp
    rw [hres, v.map_neg, padicRealValuation_p]

/-- Tame Eisenstein discriminant over `ℚ_[3]`: `X ^ 2 - C 3` has `v_3 (discr) = 1 = 2 - 1`. -/
theorem padicRealValuation_discr_X_sq_sub_three :
    padicRealValuation 3 ((X ^ 2 - C (3 : ℚ_[3])).discr) = 1 := by
  set v := padicRealValuation 3; set f : ℚ_[3][X] := X ^ 2 - C (3 : ℚ_[3])
  obtain ⟨hmon, hdeg, hc0, hc1⟩ := X_sq_sub_C_basic (3 : ℚ_[3])
  have h0 : v (f.coeff 0) = 1 := by rw [hc0, v.map_neg]; exact padicRealValuation_p (p := 3)
  have hmem : ∀ n, 0 < n → n < f.natDegree → 1 ≤ v (f.coeff n) := fun n hn0 hnd ↦ by
    rw [hdeg] at hnd; rw [show n = 1 by omega, hc1, v.map_zero]; exact le_top
  have hdeg_val : v (f.natDegree : ℚ_[3]) = 0 := by
    rw [hdeg, Nat.cast_ofNat]; have hv3 : v (3 : ℚ_[3]) = 1 := padicRealValuation_p (p := 3)
    have hval := v.map_add_eq_of_lt_right (x := (3 : ℚ_[3])) (y := (-1 : ℚ_[3]))
      (by rw [v.map_neg, v.map_one, hv3]; exact zero_lt_one)
    rwa [show (3 : ℚ_[3]) + (-1 : ℚ_[3]) = 2 by norm_num, v.map_neg, v.map_one] at hval
  obtain ⟨-, hv_discr⟩ := addValuation_discr_of_eisenstein v
    (fun _ hx ↦ exists_int_padicRealValuation hx) (by rw [hdeg]) hmon h0 hmem hdeg_val
  rw [hv_discr, hdeg]; norm_num

/-- Wild Eisenstein discriminant contrast over `ℚ_[2]`: `X ^ 2 - C 2` is monic Eisenstein of degree
`2`, yet `v_2 (2) = 1 > 0` shifts `v_2 (discr)` from `2 - 1 = 1` up to `1 + 2 · v_2 (2) = 3` by
`addValuation_discr_eq_of_forall_mem_newtonSlopes_eq`. -/
theorem padicRealValuation_discr_X_sq_sub_two :
    padicRealValuation 2 ((X ^ 2 - C (2 : ℚ_[2])).discr) = 3 := by
  set v := padicRealValuation 2; set f : ℚ_[2][X] := X ^ 2 - C (2 : ℚ_[2])
  obtain ⟨hmon, hdeg, hc0_eq, hc1⟩ := X_sq_sub_C_basic (2 : ℚ_[2])
  have hlead : v f.leadingCoeff = 0 := by rw [hmon.leadingCoeff, v.map_one]
  have h0 : v (f.coeff 0) = 1 := by rw [hc0_eq, v.map_neg]; exact padicRealValuation_p (p := 2)
  have hmem : ∀ n, 0 < n → n < f.natDegree → 1 ≤ v (f.coeff n) := fun n hn0 hnd ↦ by
    rw [hdeg] at hnd; rw [show n = 1 by omega, hc1, v.map_zero]; exact le_top
  have hslopes := newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem
  have hm : ∀ s ∈ f.newtonSlopes v, s = -(2 : ℝ)⁻¹ := fun s hs ↦ by
    rw [hslopes, hdeg] at hs; simpa using Multiset.eq_of_mem_replicate hs
  have hdom : ∀ j, 1 ≤ j → j < f.natDegree →
      (((v f.leadingCoeff).untop₀ + (v (f.natDegree : ℚ_[2])).untop₀ -
        (f.natDegree - j : ℝ) * (-(2 : ℝ)⁻¹) : ℝ) : WithTop ℝ) <
        v ((j : ℚ_[2]) * f.coeff j) := fun j hj1 hjd ↦ by
    rw [hdeg] at hjd; rw [show j = 1 by omega, hc1, mul_zero, v.map_zero]
    exact WithTop.coe_lt_top _
  obtain ⟨-, hv_eq⟩ := addValuation_discr_eq_of_forall_mem_newtonSlopes_eq v
    (by rw [hdeg]) (by rw [hc0_eq]; norm_num) hm (by rw [hdeg]; norm_num) hdom
  have hv2 : v (f.natDegree : ℚ_[2]) = 1 := by
    rw [hdeg, Nat.cast_ofNat]; exact padicRealValuation_p (p := 2)
  rw [hv_eq, hlead, hv2, hdeg, WithTop.untop₀_zero, WithTop.untop₀_one]; norm_num

end PadicWitnesses
end Polynomial
