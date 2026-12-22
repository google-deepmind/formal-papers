module

public import PaperLib.NumberTheory.Diophantine.IntersectiveSet
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.GaussLemma

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Intersective Polynomials, Minimal Intersectivity, and the Kamae–Mendès France Criterion

This module develops intersective and minimally intersective integer polynomials
(`Polynomial.IsIntersective`, `Polynomial.IsMinimallyIntersective`) and everywhere modularly
solvable polynomials (`Polynomial.IsEverywhereModSolvable`), culminating in a proof under
standard Lean axioms of the Kamae–Mendès France theorem characterizing intersective integer
polynomials of degree at least one by modular solvability modulo every integer $m > 1$.

## Main declarations

* `Polynomial.IsIntersective`, `Polynomial.HasRationalRoot`,
  `Polynomial.IsMinimallyIntersective`: intersective polynomials, existence of a rational root, and
  minimally intersective polynomials (including primitive-factor and irreducible-product criteria).
* `Polynomial.IsEverywhereModSolvable`, `Polynomial.isEverywhereModSolvable_iff_forall_prime_pow`:
  modular solvability modulo every integer $m > 1$ and Chinese Remainder prime-power reduction.
* `Polynomial.isIntersective_iff_isEverywhereModSolvable`,
  `Polynomial.IsIntersective.isEverywhereModSolvable`,
  `Polynomial.not_isIntersective_of_not_isModSolvable`: the Kamae–Mendès France criterion,
  unconditional modular necessity for all degrees, and modular obstruction.
* `Polynomial.isMinimallyIntersective_iff_natDegree_lt`,
  `Polynomial.isMinimallyIntersective_prod_iff`,
  `Polynomial.isMinimallyIntersective_prod_divByMonic_iff`: structural characterizations of
  minimally intersective polynomials.
* `Polynomial.isIntersective_X_sq`, `Polynomial.not_isMinimallyIntersective_X_sq`,
  `Polynomial.not_isIntersective_X_sq_sub_two`,
  `Polynomial.isMinimallyIntersective_berendBilu_example`: Sárközy–Furstenberg for squares,
  minimal-intersectivity failure for $X^2$, mod-$3$ obstruction for $X^2 - 2$, and the
  Berend–Bilu minimally intersective sextic $(X^2 - 13)(X^2 - 17)(X^2 - 221)$.

## References

* Bhawesh Mishra, *Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors*,
  arXiv:2102.09129 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Intersective Polynomials, Rational Roots, and Modular Solvability -/

namespace Polynomial

/-- An integer polynomial $f \in \mathbb{Z}[X]$ is *intersective* if its value set
$\{f(x) : x \in \mathbb{Z}\}$ is an intersective subset of $\mathbb{Z}$. -/
@[expose] def IsIntersective (f : Polynomial ℤ) : Prop :=
  Int.IsIntersective (Set.range fun x : ℤ ↦ f.eval x)

/-- Definitional unfolding of `Polynomial.IsIntersective`. -/
theorem isIntersective_def (f : Polynomial ℤ) :
    f.IsIntersective = Int.IsIntersective (Set.range fun x : ℤ ↦ f.eval x) := rfl

/-- Characterization of `Polynomial.IsIntersective`. -/
theorem isIntersective_iff {f : Polynomial ℤ} :
    f.IsIntersective ↔ ∀ T : Set ℤ, 0 < Int.symmUpperDensity T →
      ∃ t₁ ∈ T, ∃ t₂ ∈ T, (∃ x : ℤ, f.eval x = t₁ - t₂) ∧ t₁ ≠ t₂ := by
  simp [isIntersective_def]

/-- The zero polynomial is not intersective. -/
theorem not_isIntersective_zero : ¬ (0 : Polynomial ℤ).IsIntersective := fun h ↦
  Int.not_isIntersective_singleton_zero (h.mono (by rintro _ ⟨x, rfl⟩; simp))

/-- No constant integer polynomial $C(c)$ is intersective. -/
theorem not_isIntersective_const (c : ℤ) : ¬ (C c : Polynomial ℤ).IsIntersective := by
  intro h
  obtain ⟨s, ⟨x, rfl⟩, hne, hdvd⟩ := h.exists_dvd (m := (c.natAbs : ℤ) + 1) (by omega)
  simp only [eval_C] at hne hdvd
  have hle : ((c.natAbs : ℤ) + 1).natAbs ≤ c.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
  omega

/-- Every intersective integer polynomial is nonzero. -/
theorem IsIntersective.ne_zero {f : Polynomial ℤ} (hf : f.IsIntersective) : f ≠ 0 := by
  rintro rfl; exact not_isIntersective_zero hf

/-- Every intersective integer polynomial has degree at least $1$. -/
theorem IsIntersective.one_le_natDegree {f : Polynomial ℤ} (hf : f.IsIntersective) :
    1 ≤ f.natDegree := by
  by_contra! hlt
  rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)] at hf
  exact not_isIntersective_const _ hf

/-- An integer polynomial $f \in \mathbb{Z}[X]$ has a rational root if $f(q) = 0$ for some
$q \in \mathbb{Q}$. -/
@[expose] def HasRationalRoot (f : Polynomial ℤ) : Prop :=
  ∃ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q = 0

/-- Definitional unfolding of `Polynomial.HasRationalRoot`. -/
theorem hasRationalRoot_def (f : Polynomial ℤ) :
    f.HasRationalRoot = (∃ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q = 0) := rfl

/-- Characterization of `Polynomial.HasRationalRoot`. -/
theorem hasRationalRoot_iff {f : Polynomial ℤ} :
    f.HasRationalRoot ↔ ∃ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q = 0 := Iff.rfl

/-- Characterization of `Polynomial.HasRationalRoot` via `Polynomial.aeval`. -/
theorem hasRationalRoot_iff_aeval {f : Polynomial ℤ} :
    f.HasRationalRoot ↔ ∃ q : ℚ, Polynomial.aeval q f = 0 := by
  simp [hasRationalRoot_iff, Polynomial.aeval_def, Polynomial.eval_map]

/-- Any integer root gives a rational root. -/
theorem hasRationalRoot_of_eval_eq_zero {f : Polynomial ℤ} {x : ℤ} (hx : f.eval x = 0) :
    f.HasRationalRoot :=
  ⟨(x : ℚ), by simpa [Polynomial.eval_map] using congrArg (Int.castRingHom ℚ) hx⟩

/-- Multiplicativity of `Polynomial.HasRationalRoot`. -/
theorem hasRationalRoot_mul_iff {f g : Polynomial ℤ} :
    (f * g).HasRationalRoot ↔ f.HasRationalRoot ∨ g.HasRationalRoot := by
  simp only [hasRationalRoot_iff, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero]
  exact ⟨fun ⟨q, hq⟩ ↦ hq.elim (fun h ↦ Or.inl ⟨q, h⟩) (fun h ↦ Or.inr ⟨q, h⟩),
    fun h ↦ h.elim (fun ⟨q, hq⟩ ↦ ⟨q, Or.inl hq⟩) (fun ⟨q, hq⟩ ↦ ⟨q, Or.inr hq⟩)⟩

/-- A multiple of a polynomial with a rational root also has a rational root. -/
theorem HasRationalRoot.of_dvd {f g : Polynomial ℤ} (hdvd : g ∣ f) (hg : g.HasRationalRoot) :
    f.HasRationalRoot := by
  rcases hdvd with ⟨h, rfl⟩; exact hasRationalRoot_mul_iff.mpr (Or.inl hg)

/-- `X ^ 2 - C d` has a rational root if and only if `d` is a square in `ℤ`. -/
theorem hasRationalRoot_X_sq_sub_iff (d : ℤ) :
    (X ^ 2 - C d : Polynomial ℤ).HasRationalRoot ↔ IsSquare d := by
  simp only [hasRationalRoot_iff, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨q, hq⟩
    have hnum : (q.num : ℚ) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [← Rat.num_div_den q, div_pow] at hq; field_simp at hq ⊢; exact hq
    have hnumZ : q.num ^ 2 = d * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd, Int.natAbs_natCast] using q.reduced
    have hunit : IsUnit ((q.den : ℤ) ^ 2) :=
      (hcop.symm.pow (m := 2) (n := 2)).isUnit_of_dvd' dvd_rfl ⟨d, by linarith⟩
    have hden1 : (q.den : ℤ) = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ((dvd_pow_self _ (by norm_num)).trans hunit.dvd))
        with h1 | h1 <;> omega
    rw [hden1, one_pow, mul_one] at hnumZ
    exact ⟨q.num, by linarith [sq q.num]⟩
  · rintro ⟨k, rfl⟩; exact ⟨(k : ℚ), by simp [sq]⟩

/-- An integer polynomial $f \in \mathbb{Z}[X]$ is *minimally intersective* if $f$ is intersective,
has no rational root, and has no proper intersective divisor in $\mathbb{Z}[X]$. -/
@[expose] def IsMinimallyIntersective (f : Polynomial ℤ) : Prop :=
  f.IsIntersective ∧ ¬ f.HasRationalRoot ∧
    ∀ g : Polynomial ℤ, g ∣ f → ¬ f ∣ g → ¬ g.IsIntersective

/-- Definitional unfolding of `Polynomial.IsMinimallyIntersective`. -/
theorem isMinimallyIntersective_def (f : Polynomial ℤ) :
    f.IsMinimallyIntersective =
      (f.IsIntersective ∧ ¬ f.HasRationalRoot ∧
        ∀ g : Polynomial ℤ, g ∣ f → ¬ f ∣ g → ¬ g.IsIntersective) := rfl

/-- Characterization of `Polynomial.IsMinimallyIntersective`. -/
theorem isMinimallyIntersective_iff {f : Polynomial ℤ} :
    f.IsMinimallyIntersective ↔ f.IsIntersective ∧ ¬ f.HasRationalRoot ∧
      ∀ g : Polynomial ℤ, g ∣ f → ¬ f ∣ g → ¬ g.IsIntersective := Iff.rfl

/-- An integer polynomial $f \in \mathbb{Z}[X]$ is *everywhere modularly solvable* if $f(x) \equiv 0
\pmod{m}$ has an integer solution for every integer $m > 1$. -/
@[expose] def IsEverywhereModSolvable (f : Polynomial ℤ) : Prop :=
  ∀ m : ℕ, 1 < m → ∃ x : ℤ, (m : ℤ) ∣ f.eval x

/-- Definitional unfolding of `Polynomial.IsEverywhereModSolvable`. -/
theorem isEverywhereModSolvable_def (f : Polynomial ℤ) :
    f.IsEverywhereModSolvable = (∀ m : ℕ, 1 < m → ∃ x : ℤ, (m : ℤ) ∣ f.eval x) := rfl

/-- Characterization of `Polynomial.IsEverywhereModSolvable`. -/
theorem isEverywhereModSolvable_iff {f : Polynomial ℤ} :
    f.IsEverywhereModSolvable ↔ ∀ m : ℕ, 1 < m → ∃ x : ℤ, (m : ℤ) ∣ f.eval x := Iff.rfl

/-- Everywhere modular solvability over $m > 1$ is equivalent to modular solvability over all
positive moduli $m > 0$. -/
theorem isEverywhereModSolvable_iff_forall_pos {f : Polynomial ℤ} :
    f.IsEverywhereModSolvable ↔ ∀ m : ℕ, 0 < m → ∃ x : ℤ, (m : ℤ) ∣ f.eval x := by
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ h m (by omega)⟩
  rcases eq_or_ne m 1 with rfl | hm1; · exact ⟨0, by simp⟩
  · exact h m (by omega)

private lemma eval_map_intCast_eq {R : Type*} [CommRing R] (f : Polynomial ℤ) (x : ℤ) :
    (f.map (Int.castRingHom R)).eval (x : R) = ((f.eval x : ℤ) : R) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom R) x).symm

private lemma exists_dvd_eval_iff_zmod (f : Polynomial ℤ) (m : ℕ) :
    (∃ x : ℤ, (m : ℤ) ∣ f.eval x) ↔
      ∃ u : ZMod m, (f.map (Int.castRingHom (ZMod m))).eval u = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x : ZMod m), by
      rw [eval_map_intCast_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hx⟩
  · rintro ⟨u, hu⟩; obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
    rw [eval_map_intCast_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu; exact ⟨x, hu⟩

private lemma exists_dvd_eval_mul_iff {f : Polynomial ℤ} {m₁ m₂ : ℕ}
    (hcop : Nat.Coprime m₁ m₂) :
    (∃ x : ℤ, ((m₁ * m₂ : ℕ) : ℤ) ∣ f.eval x) ↔
      (∃ x : ℤ, (m₁ : ℤ) ∣ f.eval x) ∧ (∃ x : ℤ, (m₂ : ℤ) ∣ f.eval x) := by
  rw [exists_dvd_eval_iff_zmod, exists_dvd_eval_iff_zmod, exists_dvd_eval_iff_zmod]
  let Φ := ZMod.chineseRemainder hcop
  let π₁ : ZMod (m₁ * m₂) →+* ZMod m₁ := (RingHom.fst (ZMod m₁) (ZMod m₂)).comp Φ.toRingHom
  let π₂ : ZMod (m₁ * m₂) →+* ZMod m₂ := (RingHom.snd (ZMod m₁) (ZMod m₂)).comp Φ.toRingHom
  have hmap₁ (u) : π₁ ((f.map (Int.castRingHom _)).eval u) =
      (f.map (Int.castRingHom _)).eval (π₁ u) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (m₁ * m₂))) π₁ u
    rwa [RingHom.ext_int (π₁.comp (Int.castRingHom _)) (Int.castRingHom _)] at h
  have hmap₂ (u) : π₂ ((f.map (Int.castRingHom _)).eval u) =
      (f.map (Int.castRingHom _)).eval (π₂ u) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (m₁ * m₂))) π₂ u
    rwa [RingHom.ext_int (π₂.comp (Int.castRingHom _)) (Int.castRingHom _)] at h
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨π₁ u, by rw [← hmap₁, hu, map_zero]⟩,
      ⟨π₂ u, by rw [← hmap₂, hu, map_zero]⟩⟩, fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨Φ.symm (u₁, u₂), ?_⟩⟩
  apply Φ.injective; rw [map_zero]
  exact Prod.ext (by change π₁ _ = 0; rw [hmap₁]; simpa [π₁, Φ] using hu₁)
    (by change π₂ _ = 0; rw [hmap₂]; simpa [π₂, Φ] using hu₂)

/-- Chinese Remainder Theorem reduction: an integer polynomial $f$ is everywhere modularly solvable
if and only if $f(x) \equiv 0 \pmod{p^k}$ is solvable for every prime $p$ and exponent $k \ge 1$. -/
theorem isEverywhereModSolvable_iff_forall_prime_pow {f : Polynomial ℤ} :
    f.IsEverywhereModSolvable ↔
      ∀ p k : ℕ, p.Prime → 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ f.eval x := by
  refine ⟨fun hf p k hp hk ↦ hf (p ^ k) (one_lt_pow₀ hp.one_lt (by omega)), fun hpp ↦ ?_⟩
  rw [isEverywhereModSolvable_iff_forall_pos]; intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1; · exact ⟨0, by simp⟩
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    set k : ℕ := m.factorization p
    have hk1 : 1 ≤ k := (hp.dvd_iff_one_le_factorization hm.ne').mp (Nat.minFac_dvd m)
    set r : ℕ := m / p ^ k
    have hmul : p ^ k * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_ordCompl hp hm.ne').pow_left k
    have hr_pos : 0 < r := Nat.ordCompl_pos p hm.ne'
    have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    rw [← hmul, exists_dvd_eval_mul_iff hcop]
    exact ⟨hpp p k hp hk1, ih r (by nlinarith) hr_pos⟩

/-- The zero polynomial is trivially everywhere modularly solvable. -/
theorem isEverywhereModSolvable_zero : (0 : Polynomial ℤ).IsEverywhereModSolvable :=
  fun _ _ ↦ ⟨0, by simp⟩

/-- Divisibility preserves everywhere modular solvability. -/
theorem IsEverywhereModSolvable.of_dvd {f g : Polynomial ℤ} (hdvd : g ∣ f)
    (hg : g.IsEverywhereModSolvable) : f.IsEverywhereModSolvable := by
  rcases hdvd with ⟨h, rfl⟩; intro m hm; obtain ⟨x, hx⟩ := hg m hm
  exact ⟨x, by simpa only [eval_mul] using dvd_mul_of_dvd_left hx (h.eval x)⟩

/-! ### Section 2: The Kamae–Mendès France Criterion -/

/-- Necessity direction of the Kamae–Mendès France theorem (valid for all polynomials
$f \in \mathbb{Z}[X]$, including degree $0$): every intersective polynomial is everywhere modularly
solvable. -/
theorem IsIntersective.isEverywhereModSolvable {f : Polynomial ℤ} (hf : f.IsIntersective) :
    f.IsEverywhereModSolvable := fun m hm ↦
  let ⟨_, ⟨x, rfl⟩, _, hdvd⟩ := hf.exists_dvd (m := (m : ℤ)) (by exact_mod_cast (by omega : 1 ≤ m))
  ⟨x, hdvd⟩

/-- Modular obstruction to intersectivity: if there exists $m \ge 1$ such that $m \nmid f(x)$ for
every $x \in \mathbb{Z}$, then $f$ is not intersective. -/
theorem not_isIntersective_of_not_isModSolvable {f : Polynomial ℤ}
    (h : ∃ m : ℕ, 1 ≤ m ∧ ∀ x : ℤ, ¬ (m : ℤ) ∣ f.eval x) : ¬ f.IsIntersective := fun hf ↦ by
  obtain ⟨m, hm1, hm_not⟩ := h
  rcases eq_or_ne m 1 with rfl | hm_ne; · exact hm_not 0 (one_dvd _)
  exact let ⟨x, hx⟩ := hf.isEverywhereModSolvable m (by omega); hm_not x hx

end Polynomial

end

namespace Polynomial

section KamaeMendesFranceProof

private lemma norm_sq_sum_fourier_eq {ι : Type*} (s : Finset ι) (a : ι → ℤ) (c : ι → ℂ)
    (θ : UnitAddCircle) :
    ((‖∑ i ∈ s, c i * @AddCircle.fourier 1 (a i) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * star (c j) * @AddCircle.fourier 1 (a i - a j) θ := by
  have hmc := (Complex.mul_conj (∑ i ∈ s, c i * @AddCircle.fourier 1 (a i) θ)).symm
  rw [← Complex.normSq_eq_norm_sq, hmc, ← Complex.star_def, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, Complex.star_def, ← AddCircle.fourier_neg, show a i - a j =
      a i + -a j by ring, AddCircle.fourier_add]
  ring

private noncomputable def trigDensity (S : Finset ℤ) (θ : UnitAddCircle) : ℝ :=
  (S.card : ℝ)⁻¹ * ‖∑ t ∈ S, @AddCircle.fourier 1 t θ‖ ^ 2

private lemma continuous_trigDensity (S : Finset ℤ) : Continuous (trigDensity S) := by
  unfold trigDensity; fun_prop

private lemma integral_trigDensity_mul_fourier (S : Finset ℤ) (h : ℤ) :
    ∫ θ : UnitAddCircle, (trigDensity S θ : ℂ) * @AddCircle.fourier 1 h θ ∂AddCircle.haarAddCircle =
      (S.card : ℂ)⁻¹ * ∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ - t₂ + h = 0 then (1 : ℂ) else 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hfun : (fun θ : UnitAddCircle ↦ (trigDensity S θ : ℂ) * @AddCircle.fourier 1 h θ) =
      fun θ ↦ (S.card : ℂ)⁻¹ * ∑ t₁ ∈ S, ∑ t₂ ∈ S, @AddCircle.fourier 1 (t₁ - t₂ + h) θ := by
    ext θ; dsimp only [trigDensity]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc]; congr 1
    have hnorm := norm_sq_sum_fourier_eq S id (fun _ ↦ (1 : ℂ)) θ
    simp only [id_eq, one_mul, star_one] at hnorm
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₂ _ ↦ (AddCircle.fourier_add).symm
  rw [hfun, MeasureTheory.integral_const_mul]; congr 1
  have hint (t₁ t₂ : ℤ) : MeasureTheory.Integrable
      (fun θ : UnitAddCircle ↦ @AddCircle.fourier 1 (t₁ - t₂ + h) θ) AddCircle.haarAddCircle :=
    ((AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ fun t₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun t₂ _ ↦ hint t₁ t₂]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun t₂ _ ↦ hint t₁ t₂]
  exact Finset.sum_congr rfl fun t₂ _ ↦
    AddCircle.integral_fourier_haarAddCircle (T := (1 : ℝ)) (t₁ - t₂ + h)

private noncomputable def trigMeasure (S : Finset ℤ) (hS : S.Nonempty) :
    MeasureTheory.ProbabilityMeasure UnitAddCircle :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  ⟨AddCircle.haarAddCircle.withDensity (fun θ ↦ ENNReal.ofReal (trigDensity S θ)), ⟨by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.setLIntegral_univ]
    have hint : MeasureTheory.Integrable (trigDensity S) AddCircle.haarAddCircle :=
      (continuous_trigDensity S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ θ : UnitAddCircle, trigDensity S θ ∂AddCircle.haarAddCircle = 1 := by
      have h0 := integral_trigDensity_mul_fourier S 0
      simp only [AddCircle.fourier_zero, mul_one, add_zero, sub_eq_zero] at h0
      have hsum : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then (1 : ℂ) else 0) = (S.card : ℂ) := by simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'),
        integral_complex_ofReal] at h0
      exact Complex.ofReal_injective h0
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun θ ↦ by dsimp only [trigDensity]; positivity),
      h1, ENNReal.ofReal_one]⟩⟩

private lemma integral_trigMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ℤ) (hS : S.Nonempty) (f : UnitAddCircle → E) :
    ∫ θ : UnitAddCircle, f θ ∂(trigMeasure S hS : MeasureTheory.Measure UnitAddCircle) =
      ∫ θ : UnitAddCircle, (trigDensity S θ) • f θ ∂AddCircle.haarAddCircle := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  change ∫ θ, f θ ∂(AddCircle.haarAddCircle.withDensity
    (fun θ ↦ ENNReal.ofReal (trigDensity S θ))) = _
  rw [_root_.integral_withDensity_eq_integral_toReal_smul
    (continuous_trigDensity S).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by dsimp only [trigDensity]; positivity)]

private lemma integral_trigMeasure_fourier_eq_zero {S : Finset ℤ} (hS : S.Nonempty) {h : ℤ}
    (hh : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ - t₂ ≠ h) :
    ∫ θ : UnitAddCircle, @AddCircle.fourier 1 h θ ∂(trigMeasure S hS : MeasureTheory.Measure
        UnitAddCircle) =
      0 := by
  rw [integral_trigMeasure_eq S hS]
  simp_rw [Complex.real_smul]; rw [integral_trigDensity_mul_fourier S h]
  have hzero : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ - t₂ + h = 0 then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ by
      simp [show t₁ - t₂ + h ≠ 0 from fun heq ↦ hh t₂ ht₂ t₁ ht₁ (by omega)]
  rw [hzero, mul_zero]

private noncomputable def fejerKernel (M : ℕ) (θ : UnitAddCircle) : ℝ :=
  ((M : ℝ) ^ 2)⁻¹ * ‖∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ‖ ^ 2

private lemma fejerKernel_integral_ge {S : Finset ℤ} (hS : S.Nonempty) {N M : ℕ}
    (hsub : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) (hM : 1 ≤ M) :
    (S.card : ℝ) / ((2 * N + M : ℕ) : ℝ) ≤
      ∫ θ : UnitAddCircle, fejerKernel M θ
        ∂(trigMeasure S hS : MeasureTheory.Measure UnitAddCircle) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [integral_trigMeasure_eq S hS]; simp_rw [smul_eq_mul]
  let I_SM : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) + (M : ℤ) - 1)
  have hcard_I : I_SM.card = 2 * N + M := by
    rw [Int.card_Icc,
      show (N : ℤ) + (M : ℤ) - 1 + 1 - -(N : ℤ) = ((2 * N + M : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  classical
  let c : ℤ → ℕ := fun s ↦ ((S ×ˢ Finset.range M).filter fun p ↦ p.1 + (p.2 : ℤ) = s).card
  have hmaps : ∀ p ∈ S ×ˢ Finset.range M, p.1 + (p.2 : ℤ) ∈ I_SM := fun p hp ↦
    Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp (hsub (Finset.mem_product.mp hp).1); omega,
      by have := Finset.mem_Icc.mp (hsub (Finset.mem_product.mp hp).1)
         have := Finset.mem_range.mp (Finset.mem_product.mp hp).2; omega⟩
  have hsum_c : ∑ s ∈ I_SM, (c s : ℝ) = (S.card : ℝ) * (M : ℝ) := by
    have hnat : ∑ s ∈ I_SM, c s = (S ×ˢ Finset.range M).card := by
      simpa [c] using Finset.sum_fiberwise_of_maps_to (f := fun _ ↦ (1 : ℕ)) hmaps
    rw [← Nat.cast_sum, hnat, Finset.card_product, Finset.card_range, Nat.cast_mul]
  have hprod_eq (θ : UnitAddCircle) :
      (∑ t ∈ S, @AddCircle.fourier 1 t θ) * (∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ) =
        ∑ s ∈ I_SM, (c s : ℂ) * @AddCircle.fourier 1 s θ := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to
      (f := fun p : ℤ × ℕ ↦ @AddCircle.fourier 1 (p.1 + (p.2 : ℤ)) θ) hmaps
    rw [Finset.sum_congr rfl fun x _ ↦ (AddCircle.fourier_add).symm, ← hfib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  have hint_sq :
      ∫ θ : UnitAddCircle,
          ‖(∑ t ∈ S, @AddCircle.fourier 1 t θ) * (∑ m ∈ Finset.range M, @AddCircle.fourier 1
              (m : ℤ) θ)‖ ^ 2
          ∂AddCircle.haarAddCircle = ∑ s ∈ I_SM, (c s : ℝ) ^ 2 := by
    have hC : ∫ θ : UnitAddCircle, ((‖∑ s ∈ I_SM,
        (c s : ℂ) * @AddCircle.fourier 1 s θ‖ ^ 2 : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle = ∑ s ∈ I_SM, ((c s : ℂ) ^ 2) := by
      have hnorm :
          (fun θ : UnitAddCircle ↦ ((‖∑ s ∈ I_SM,
              (c s : ℂ) * @AddCircle.fourier 1 s θ‖ ^ 2 : ℝ) : ℂ)) =
          fun θ ↦ ∑ s₁ ∈ I_SM, ∑ s₂ ∈ I_SM, (c s₁ : ℂ) * (c s₂ : ℂ) * @AddCircle.fourier 1 (s₁ -
              s₂) θ := by
        ext θ
        simpa [Complex.star_def] using norm_sq_sum_fourier_eq I_SM id (fun s ↦ (c s : ℂ)) θ
      rw [hnorm]
      have hint_term (s₁ s₂ : ℤ) : MeasureTheory.Integrable
          (fun θ : UnitAddCircle ↦ (c s₁ : ℂ) * (c s₂ : ℂ) * @AddCircle.fourier 1 (s₁ - s₂) θ)
          AddCircle.haarAddCircle :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum _ fun s₁ _ ↦
        MeasureTheory.integrable_finsetSum _ fun s₂ _ ↦ hint_term s₁ s₂]
      refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun s₂ _ ↦ hint_term s₁ s₂]
      have hrow : ∀ s₂ ∈ I_SM, (∫ θ : UnitAddCircle,
          (c s₁ : ℂ) * (c s₂ : ℂ) * @AddCircle.fourier 1 (s₁ - s₂) θ ∂AddCircle.haarAddCircle) =
          if s₁ = s₂ then (c s₁ : ℂ) ^ 2 else 0 := fun s₂ _ ↦ by
        rw [MeasureTheory.integral_const_mul]
        simp only [AddCircle.integral_fourier_haarAddCircle, sub_eq_zero]
        split_ifs with heq
        · subst heq; ring
        · simp
      rw [Finset.sum_congr rfl hrow]; simp [hs₁]
    rw [integral_complex_ofReal] at hC
    have hR : ∫ θ : UnitAddCircle, ‖∑ s ∈ I_SM, (c s : ℂ) * @AddCircle.fourier 1 s θ‖ ^ 2
        ∂AddCircle.haarAddCircle = ∑ s ∈ I_SM, (c s : ℝ) ^ 2 :=
      Complex.ofReal_injective (hC.trans (by simp))
    simp_rw [hprod_eq]; exact hR
  have heq_int : (∫ θ : UnitAddCircle, trigDensity S θ * fejerKernel M θ ∂AddCircle.haarAddCircle) =
      (S.card : ℝ)⁻¹ * ((M : ℝ) ^ 2)⁻¹ * ∑ s ∈ I_SM, (c s : ℝ) ^ 2 := by
    have hfun : (fun θ : UnitAddCircle ↦ trigDensity S θ * fejerKernel M θ) =
        fun θ ↦ ((S.card : ℝ)⁻¹ * ((M : ℝ) ^ 2)⁻¹) *
          ‖(∑ t ∈ S, @AddCircle.fourier 1 t θ) * (∑ m ∈ Finset.range M, @AddCircle.fourier 1
              (m : ℤ) θ)‖ ^ 2 := by
      ext θ; dsimp only [trigDensity, fejerKernel]; rw [norm_mul, mul_pow]; ring
    rw [hfun, MeasureTheory.integral_const_mul, hint_sq]
  rw [heq_int]
  have hcs : ((S.card : ℝ) * (M : ℝ)) ^ 2 ≤ ((2 * N + M : ℕ) : ℝ) * ∑ s ∈ I_SM, (c s : ℝ) ^ 2 := by
    have h0 : 0 ≤ ∑ x ∈ I_SM, ∑ y ∈ I_SM, ((c x : ℝ) - (c y : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (∑ x ∈ I_SM, ∑ y ∈ I_SM, ((c x : ℝ) - (c y : ℝ)) ^ 2) =
        ∑ x ∈ I_SM, ((I_SM.card : ℝ) * (c x : ℝ) ^ 2 - 2 * (c x : ℝ) * (∑ y ∈ I_SM, (c y : ℝ)) +
          ∑ y ∈ I_SM, (c y : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h0
    rw [← hsum_c, ← hcard_I]; linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < ((2 * N + M : ℕ) : ℝ))]
  calc (S.card : ℝ)
      = ((S.card : ℝ) * (M : ℝ)) ^ 2 * ((S.card : ℝ)⁻¹ * ((M : ℝ) ^ 2)⁻¹) := by field_simp
    _ ≤ (((2 * N + M : ℕ) : ℝ) * ∑ s ∈ I_SM, (c s : ℝ) ^ 2) *
          ((S.card : ℝ)⁻¹ * ((M : ℝ) ^ 2)⁻¹) := by gcongr
    _ = (S.card : ℝ)⁻¹ * ((M : ℝ) ^ 2)⁻¹ * (∑ s ∈ I_SM, (c s : ℝ) ^ 2) *
          ((2 * N + M : ℕ) : ℝ) := by ring

private lemma tendsto_fejerKernel (θ : UnitAddCircle) :
    Filter.Tendsto (fun M : ℕ ↦ fejerKernel M θ) Filter.atTop
      (nhds (Set.indicator ({0} : Set UnitAddCircle) (fun _ ↦ (1 : ℝ)) θ)) := by
  by_cases hθ : θ = 0
  · subst hθ; simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    dsimp only [fejerKernel]; simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  · simp only [Set.mem_singleton_iff, hθ, not_false_eq_true, Set.indicator_of_notMem]
    have hne1 : @AddCircle.fourier 1 1 θ ≠ 1 := fun heq ↦ by
      rw [AddCircle.fourier_one] at heq
      exact hθ (AddCircle.injective_toCircle one_ne_zero
        (Circle.coe_injective (by simpa using heq)))
    have hsub_pos : 0 < ‖@AddCircle.fourier 1 1 θ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    set C : ℝ := 4 / ‖@AddCircle.fourier 1 1 θ - 1‖ ^ 2
    have hlim : Filter.Tendsto (fun M : ℕ ↦ C * (1 / (M : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [fejerKernel]; positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    dsimp only [fejerKernel]
    have hpow : ∀ m : ℕ, @AddCircle.fourier 1 (m : ℤ) θ = (@AddCircle.fourier 1 1 θ) ^ m :=
        fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih,
          pow_succ]
    simp_rw [hpow, geom_sum_eq hne1 M, norm_div]
    have hnum : ‖(@AddCircle.fourier 1 1 θ) ^ M - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe]; norm_num)
    have hsq : (‖(@AddCircle.fourier 1 1 θ) ^ M - 1‖ / ‖@AddCircle.fourier 1 1 θ - 1‖) ^ 2 ≤ C := by
      rw [show C = (2 / ‖@AddCircle.fourier 1 1 θ - 1‖) ^ 2 by dsimp only [C]; ring]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hnum hsub_pos.le) 2
    calc ((M : ℝ) ^ 2)⁻¹ * (‖(@AddCircle.fourier 1 1 θ) ^ M - 1‖ / ‖@AddCircle.fourier 1 1 θ -
        1‖) ^ 2
        ≤ ((M : ℝ) ^ 2)⁻¹ * C := by gcongr
      _ = C * (1 / (M : ℝ)) ^ 2 := by ring

private lemma exists_density_limit_measure {T : Set ℤ} (hT : 0 < Int.symmUpperDensity T) :
    ∃ μ : MeasureTheory.ProbabilityMeasure UnitAddCircle,
      Int.symmUpperDensity T ≤
        (μ : MeasureTheory.Measure UnitAddCircle).real ({0} : Set UnitAddCircle) ∧
      ∀ h : ℤ, h ≠ 0 → h ∉ Set.image2 (· - ·) T T →
        ∫ θ : UnitAddCircle, @AddCircle.fourier 1 h θ ∂(μ : MeasureTheory.Measure UnitAddCircle) =
            0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  classical
  set δ : ℝ := Int.symmUpperDensity T
  let ratio : ℕ → ℝ := fun N ↦
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)).card : ℝ) / ((2 * N + 1 : ℕ) : ℝ)
  have hlim_ratio : Filter.limsup ratio Filter.atTop = δ := by rw [← Int.symmUpperDensity_def T]
  obtain ⟨seq₀, hseq₀_lim, hseq₀_atTop⟩ := exists_seq_tendsto_limsup
    (Int.isCoboundedUnder_le_symmUpperDensity T) (Int.isBoundedUnder_le_symmUpperDensity T)
  rw [hlim_ratio] at hseq₀_lim
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hseq₀_lim.eventually (lt_mem_nhds hT))
  let seq : ℕ → ℕ := fun k ↦ seq₀ (k + K₀)
  have hseq_lim : Filter.Tendsto (fun k ↦ ratio (seq k)) Filter.atTop (nhds δ) :=
    hseq₀_lim.comp (Filter.tendsto_add_atTop_nat K₀)
  have hseq_atTop : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    hseq₀_atTop.comp (Filter.tendsto_add_atTop_nat K₀)
  let Tk : ℕ → Finset ℤ := fun k ↦ (Finset.Icc (-(seq k : ℤ)) (seq k : ℤ)).filter (· ∈ T)
  have hTk_ne : ∀ k : ℕ, (Tk k).Nonempty := fun k ↦ Finset.card_pos.mp (by
    have hpos : 0 < ratio (seq k) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    by_contra! h0; simp [ratio, Tk, Nat.eq_zero_of_le_zero h0] at hpos)
  let μk : ℕ → MeasureTheory.ProbabilityMeasure UnitAddCircle :=
    fun k ↦ trigMeasure (Tk k) (hTk_ne k)
  obtain ⟨μ, hμ_cl⟩ := exists_clusterPt_of_compactSpace (Filter.map μk Filter.atTop)
  have hμ_mc : MapClusterPt μ Filter.atTop μk := hμ_cl
  refine ⟨μ, ?_, ?_⟩
  · have hfejer_ge : ∀ M : ℕ, 1 ≤ M →
        δ ≤ ∫ θ : UnitAddCircle, fejerKernel M θ ∂(μ : MeasureTheory.Measure UnitAddCircle) := by
      intro M hM
      let F : MeasureTheory.ProbabilityMeasure UnitAddCircle → ℝ :=
        fun ν ↦ ∫ θ : UnitAddCircle, fejerKernel M θ ∂(ν : MeasureTheory.Measure UnitAddCircle)
      have hF_cont : Continuous F :=
        MeasureTheory.ProbabilityMeasure.continuous_integral_of_compactSpace
          (ContinuousMap.mk (fejerKernel M) (by unfold fejerKernel; fun_prop))
      have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (F ∘ μk) :=
        ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦
          MeasureTheory.integral_nonneg fun _ ↦ by dsimp only [fejerKernel]; positivity)⟩
      have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (F ∘ μk) :=
        ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ by
          refine (MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ by dsimp only [fejerKernel]; positivity)
            (MeasureTheory.integrable_const 1)
            (Filter.Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp)
          dsimp only [fejerKernel]; rw [inv_mul_le_one₀ (by positivity)]
          have hnorm : ‖∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ‖ ≤ (M : ℝ) :=
            (norm_sum_le _ _).trans_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe])
          nlinarith [norm_nonneg (∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ)])⟩
      let lb : ℕ → ℝ := fun k ↦ ((Tk k).card : ℝ) / ((2 * seq k + M : ℕ) : ℝ)
      have hlb_lim : Filter.Tendsto lb Filter.atTop (nhds δ) := by
        have hfac : ∀ᶠ k : ℕ in Filter.atTop,
            lb k = ratio (seq k) * (((2 * seq k + 1 : ℕ) : ℝ) / ((2 * seq k + M : ℕ) : ℝ)) := by
          filter_upwards [hseq_atTop.eventually_ge_atTop 1] with k hk
          dsimp only [lb, ratio, Tk]
          field_simp [Nat.cast_ne_zero.mpr (by omega : 2 * seq k + 1 ≠ 0)]
        have hratio_one : Filter.Tendsto
            (fun k : ℕ ↦ ((2 * seq k + 1 : ℕ) : ℝ) / ((2 * seq k + M : ℕ) : ℝ))
            Filter.atTop (nhds 1) := by
          have hnum : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 2) := by
            simpa only [add_zero] using
              (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
          have hden : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) + (M : ℝ) / (n : ℝ))
              Filter.atTop (nhds 2) := by
            simpa only [mul_one_div, mul_zero, add_zero] using
              (tendsto_const_nhds (x := (2 : ℝ))).add
                (tendsto_one_div_atTop_nhds_zero_nat.const_mul (M : ℝ))
          have hdiv2 : (2 : ℝ) / 2 = 1 := by norm_num
          have h1 : Filter.Tendsto
              (fun n : ℕ ↦ ((2 : ℝ) + 1 / (n : ℝ)) / ((2 : ℝ) + (M : ℝ) / (n : ℝ)))
              Filter.atTop (nhds 1) := hdiv2 ▸ hnum.div hden (by norm_num)
          refine (h1.comp hseq_atTop).congr' ?_
          filter_upwards [hseq_atTop.eventually_ge_atTop 1] with k hk
          change (2 + 1 / (seq k : ℝ)) / (2 + (M : ℝ) / (seq k : ℝ)) =
            ((2 * seq k + 1 : ℕ) : ℝ) / ((2 * seq k + M : ℕ) : ℝ)
          have hk0 : (seq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hk0]
        have hmul_lim : Filter.Tendsto
            (fun k : ℕ ↦ ratio (seq k) * (((2 * seq k + 1 : ℕ) : ℝ) / ((2 * seq k + M : ℕ) : ℝ)))
            Filter.atTop (nhds δ) := by
          simpa only [mul_one] using hseq_lim.mul hratio_one
        exact hmul_lim.congr' (hfac.mono fun k hk ↦ hk.symm)
      calc δ = Filter.liminf lb Filter.atTop := hlb_lim.liminf_eq.symm
        _ ≤ Filter.liminf (F ∘ μk) Filter.atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦
              fejerKernel_integral_ge (hTk_ne k) (Finset.filter_subset _ _) hM)
              hlb_lim.isBoundedUnder_ge hbdd_le.isCobounded_ge
        _ ≤ F μ := (hμ_mc.continuousAt_comp hF_cont.continuousAt).liminf_le hbdd_ge
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (μ : MeasureTheory.Measure UnitAddCircle)) (fun _ ↦ (1 : ℝ))
      (fun M ↦ (by unfold fejerKernel; fun_prop : Continuous (fejerKernel M)).aestronglyMeasurable)
      (MeasureTheory.integrable_const 1)
      (fun M ↦ Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (by dsimp only [fejerKernel]; positivity)]
        rcases Nat.eq_zero_or_pos M with rfl | hM; · simp [fejerKernel]
        dsimp only [fejerKernel]; rw [inv_mul_le_one₀ (by positivity)]
        have hnorm : ‖∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ‖ ≤ (M : ℝ) :=
          (norm_sum_le _ _).trans_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe])
        nlinarith [norm_nonneg (∑ m ∈ Finset.range M, @AddCircle.fourier 1 (m : ℤ) θ)])
      (Filter.Eventually.of_forall tendsto_fejerKernel)
    rw [MeasureTheory.integral_indicator (measurableSet_singleton 0),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hdct
    exact ge_of_tendsto hdct (Filter.eventually_ge_atTop 1 |>.mono fun M hM ↦ hfejer_ge M hM)
  · intro h _ hnot
    let G : MeasureTheory.ProbabilityMeasure UnitAddCircle → ℂ :=
      fun ν ↦ ∫ θ : UnitAddCircle, @AddCircle.fourier 1 h θ ∂(ν : MeasureTheory.Measure
          UnitAddCircle)
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ν ↦
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
        continuousAt_id (BoundedContinuousFunction.mkOfCompact (@AddCircle.fourier 1 h))
    have hcl_G : ClusterPt (G μ) (Filter.map (G ∘ μk) Filter.atTop) :=
      (hμ_mc.continuousAt_comp hG_cont.continuousAt).clusterPt
    have hlim_zero : Filter.Tendsto (G ∘ μk) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun k ↦ (integral_trigMeasure_fourier_eq_zero (hTk_ne k)
        fun t₁ ht₁ t₂ ht₂ heq ↦ hnot ⟨t₁, (Finset.mem_filter.mp ht₁).2,
          t₂, (Finset.mem_filter.mp ht₂).2, heq⟩).symm
    exact eq_of_nhds_neBot (hcl_G.mono hlim_zero).neBot

private lemma tendsto_avg_Icc_of_periodic {u : ℕ → ℂ} (hu_norm : ∀ n, ‖u n‖ ≤ 1) {q : ℕ}
    (hq : 1 ≤ q) (hu_per : ∀ n, u (n + q) = u n) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n)
      Filter.atTop (nhds ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, u j)) := by
  have hIcc : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, u n = ∑ j ∈ Finset.range N, u (j + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
  have hu_per_mul : ∀ m n : ℕ, u (n + m * q) = u n := fun m ↦ by
    induction m with
    | zero => intro n; simp
    | succ m ih => intro n; rw [Nat.succ_mul, ← Nat.add_assoc, hu_per, ih]
  have hsum_shift : ∑ j ∈ Finset.range q, u (j + 1) = ∑ j ∈ Finset.range q, u j := by
    have h1 := Finset.sum_range_succ' u q
    have h2 := Finset.sum_range_succ u q
    have hu0 : u q = u 0 := by simpa using hu_per 0
    rw [hu0] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have hsum_mul : ∀ m : ℕ, ∑ j ∈ Finset.range (m * q), u (j + 1) =
      (m : ℂ) * ∑ j ∈ Finset.range q, u j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih,
        show ∑ x ∈ Finset.range q, u (m * q + x + 1) = ∑ j ∈ Finset.range q, u j from
          (Finset.sum_congr rfl fun x _ ↦ by
            rw [show m * q + x + 1 = x + 1 + m * q by omega, hu_per_mul]).trans hsum_shift]
      push_cast; ring
  set S : ℂ := ∑ j ∈ Finset.range q, u j
  have hS_norm : ‖(q : ℂ)⁻¹ * S‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hq), mul_one]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hu_norm j).trans_eq (by simp))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * (q : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, u n =
      ((N / q : ℕ) : ℂ) * S + ∑ r ∈ Finset.range (N % q), u ((N / q) * q + r + 1) := by
    rw [hIcc]; conv_lhs => rw [← Nat.div_add_mod' N q]
    rw [Finset.sum_range_add, hsum_mul (N / q)]
  have hdivN : ((N / q : ℕ) : ℂ) * S =
      (N : ℂ) * ((q : ℂ)⁻¹ * S) - ((N % q : ℕ) : ℂ) * ((q : ℂ)⁻¹ * S) := by
    have hnat : (N : ℂ) = ((N / q : ℕ) : ℂ) * (q : ℂ) + ((N % q : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod' N q).symm
    have hmul : ((N / q : ℕ) : ℂ) = ((N : ℂ) - ((N % q : ℕ) : ℂ)) * (q : ℂ)⁻¹ := by
      field_simp [hq0]; linear_combination -hnat
    rw [hmul]; ring
  rw [hsplit, hdivN,
    show (N : ℂ)⁻¹ * ((N : ℂ) * ((q : ℂ)⁻¹ * S) - ((N % q : ℕ) : ℂ) * ((q : ℂ)⁻¹ * S) +
      ∑ r ∈ Finset.range (N % q), u ((N / q) * q + r + 1)) - (q : ℂ)⁻¹ * S =
      (N : ℂ)⁻¹ * ((∑ r ∈ Finset.range (N % q), u ((N / q) * q + r + 1)) -
        ((N % q : ℕ) : ℂ) * ((q : ℂ)⁻¹ * S)) by field_simp [hN0]; ring]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hrem1 : ‖∑ r ∈ Finset.range (N % q), u ((N / q) * q + r + 1)‖ ≤ (q : ℝ) :=
    (norm_sum_le _ _).trans (((Finset.sum_le_sum fun _ _ ↦ hu_norm _).trans_eq (by simp)).trans
      (Nat.cast_le.mpr (Nat.mod_lt N hq).le))
  have hrem2 : ‖((N % q : ℕ) : ℂ) * ((q : ℂ)⁻¹ * S)‖ ≤ (q : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    calc ((N % q : ℕ) : ℝ) * ‖(q : ℂ)⁻¹ * S‖ ≤ ((N % q : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (q : ℝ) := by rw [mul_one]; exact_mod_cast (Nat.mod_lt N hq).le
  calc (N : ℝ)⁻¹ * ‖(∑ r ∈ Finset.range (N % q), u ((N / q) * q + r + 1)) -
        ((N % q : ℕ) : ℂ) * ((q : ℂ)⁻¹ * S)‖
      ≤ (N : ℝ)⁻¹ * ((q : ℝ) + (q : ℝ)) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add hrem1 hrem2)
    _ = 2 * (q : ℝ) * (1 / (N : ℝ)) := by ring

private lemma fourier_one_coe_rat_eq_one_of_dvd (q : ℚ) {a : ℤ}
    (hd : (q.den : ℤ) ∣ a) : @AddCircle.fourier 1 a ((q : ℝ) : UnitAddCircle) = 1 := by
  rcases hd with ⟨c, rfl⟩; rw [AddCircle.fourier_coe_apply]
  have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def]; field_simp
  have hreal : (((q.den : ℤ) * c : ℤ) : ℝ) * (q : ℝ) = ((c * q.num : ℤ) : ℝ) := by
    push_cast
    calc (q.den : ℝ) * (c : ℝ) * (q : ℝ) = (c : ℝ) * ((q.den : ℝ) * (q : ℝ)) := by ring
      _ = (c : ℝ) * (q.num : ℝ) := by rw [hmul]
  have hcomplex : ((((q.den : ℤ) * c : ℤ) : ℂ) * ((q : ℝ) : ℂ)) = ((c * q.num : ℤ) : ℂ) := by
    exact_mod_cast hreal
  rw [show (2 * ↑Real.pi * Complex.I * ↑((q.den : ℤ) * c) * ((q : ℝ) : ℂ) / ((1 : ℝ) : ℂ) : ℂ) =
      ((c * q.num : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
    rw [Complex.ofReal_one, div_one, mul_assoc (2 * ↑Real.pi * Complex.I), hcomplex]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (c * q.num)

private lemma tendsto_avg_fourier_irrational {f : Polynomial ℤ} (hdeg : 1 ≤ f.natDegree)
    (m : ℕ) (hm : 1 ≤ m) (x₀ : ℤ) {x : ℝ} (hx : Irrational x) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        @AddCircle.fourier 1 (f.eval ((m : ℤ) * (n : ℤ) + x₀)) (x : UnitAddCircle))
      Filter.atTop (nhds 0) := by
  let Pk : Polynomial ℤ := f.comp (C (m : ℤ) * X + C x₀)
  have hm0 : m ≠ 0 := by omega
  have hlin_deg : (C (m : ℤ) * X + C x₀ : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hPk_deg : Pk.natDegree = f.natDegree := by rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hlead_ne : Pk.coeff f.natDegree ≠ 0 := by
    rw [← hPk_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
  let Q : Polynomial ℝ := C x * Pk.map (Int.castRingHom ℝ)
  have hQ_irr : ∃ l : ℕ, 1 ≤ l ∧ Irrational (Q.coeff l) := by
    refine ⟨f.natDegree, hdeg, ?_⟩
    simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom]
    rw [mul_comm]; exact hx.intCast_mul hlead_ne
  refine (((Real.isEquidistributedModOne_polynomial_eval_iff Q).mpr hQ_irr).tendsto_stdExp
    (h := 1) le_rfl).congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfourier : @AddCircle.fourier 1 (f.eval ((m : ℤ) * (n : ℤ) + x₀)) (x : UnitAddCircle) =
      CircleMethod.stdExp (((f.eval ((m : ℤ) * (n : ℤ) + x₀) : ℤ) : ℝ) * x) := by
    rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]; congr 1; push_cast; ring
  have hPk_eval : Pk.eval (n : ℤ) = f.eval ((m : ℤ) * (n : ℤ) + x₀) := by
    simp [Pk, Polynomial.eval_comp]
  have hQ_eval : (1 : ℕ) * Q.eval (n : ℝ) = ((f.eval ((m : ℤ) * (n : ℤ) + x₀) : ℤ) : ℝ) * x := by
    simp only [Nat.cast_one, one_mul, Q, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (n : ℝ) = ((n : ℤ) : ℝ) by simp, eval_map_intCast_eq, hPk_eval]; ring
  rw [hQ_eval, hfourier]

end KamaeMendesFranceProof

end Polynomial

@[expose] public section

namespace Polynomial

/-- Sufficiency direction of the Kamae–Mendès France theorem: if $\deg f \ge 1$ and $f$ is
everywhere modularly solvable, then $f$ is intersective. -/
theorem IsEverywhereModSolvable.isIntersective {f : Polynomial ℤ} (hdeg : 1 ≤ f.natDegree)
    (hf : f.IsEverywhereModSolvable) : f.IsIntersective := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [isIntersective_iff]; intro T hT; by_contra! hdisj
  obtain ⟨μ, hμ_zero, hμ_fourier⟩ := exists_density_limit_measure hT
  have hμ_eval : ∀ x : ℤ, f.eval x ≠ 0 →
      ∫ θ : UnitAddCircle, @AddCircle.fourier 1
          (f.eval x) θ ∂(μ : MeasureTheory.Measure UnitAddCircle) = 0 :=
    fun x hx0 ↦ hμ_fourier (f.eval x) hx0 fun ⟨t₁, ht₁, t₂, ht₂, heq⟩ ↦
      hx0 (heq ▸ sub_eq_zero.mpr (hdisj t₁ ht₁ t₂ ht₂ ⟨x, heq.symm⟩))
  have hx_sol : ∀ k : ℕ, ∃ x₀ : ℤ, ((k.factorial : ℕ) : ℤ) ∣ f.eval x₀ := fun k ↦ by
    rcases le_or_gt k.factorial 1 with h1 | hgt
    · exact ⟨0, by simp [le_antisymm h1 (Nat.factorial_pos k)]⟩
    · exact hf k.factorial hgt
  choose xk hxk using hx_sol
  let fk : ℕ → ℕ → ℤ := fun k n ↦ f.eval ((k.factorial : ℤ) * (n : ℤ) + xk k)
  let Pk : ℕ → Polynomial ℤ := fun k ↦ f.comp (C (k.factorial : ℤ) * X + C (xk k))
  have hPk_eval : ∀ k n : ℕ, (Pk k).eval (n : ℤ) = fk k n := fun k n ↦ by
    simp [Pk, fk, Polynomial.eval_comp]
  have hPk_ne : ∀ k : ℕ, Pk k ≠ 0 := fun k ↦ by
    have hk0 : k.factorial ≠ 0 := (Nat.factorial_pos k).ne'
    have hlin : (C (k.factorial : ℤ) * X + C (xk k) : Polynomial ℤ).natDegree = 1 := by
      compute_degree!
    exact Polynomial.ne_zero_of_natDegree_gt (n := 0)
      (by rw [Polynomial.natDegree_comp, hlin, mul_one]; omega)
  have hfk_dvd : ∀ k n : ℕ, ((k.factorial : ℕ) : ℤ) ∣ fk k n := fun k n ↦
    (dvd_sub_left (hxk k)).mp (dvd_trans ⟨(n : ℤ), by ring⟩
      (Polynomial.sub_dvd_eval_sub ((k.factorial : ℤ) * (n : ℤ) + xk k) (xk k) f))
  let avgF : ℕ → ℕ → UnitAddCircle → ℂ := fun k N θ ↦
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, @AddCircle.fourier 1 (fk k n) θ
  have havgF_norm : ∀ k N : ℕ, ∀ θ : UnitAddCircle, ‖avgF k N θ‖ ≤ 1 := fun k N θ ↦ by
    dsimp only [avgF]; rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN), mul_one]
    exact (norm_sum_le _ _).trans_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe])
  have hint_avgF : ∀ k : ℕ,
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ θ : UnitAddCircle, avgF k N θ ∂(μ : MeasureTheory.Measure UnitAddCircle))
        Filter.atTop (nhds 0) := fun k ↦ by
    let C : ℝ := ((Pk k).roots.toFinset.card : ℝ)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C)
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [avgF]
    have hint_n (n : ℕ) : MeasureTheory.Integrable (fun θ : UnitAddCircle ↦ @AddCircle.fourier 1
        (fk k n) θ)
        (μ : MeasureTheory.Measure UnitAddCircle) :=
      ((AddCircle.fourier _).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_eq : (∫ θ : UnitAddCircle, avgF k N θ ∂(μ : MeasureTheory.Measure UnitAddCircle)) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          ∫ θ : UnitAddCircle, @AddCircle.fourier 1 (fk k n) θ
            ∂(μ : MeasureTheory.Measure UnitAddCircle) := by
      dsimp only [avgF]; rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun n _ ↦ hint_n n]
    rw [hint_eq, norm_mul, norm_inv, Complex.norm_natCast]
    classical
    let ZN : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ fk k n = 0
    have hsum_split : (∑ n ∈ Finset.Icc 1 N,
          ∫ θ : UnitAddCircle, @AddCircle.fourier 1
              (fk k n) θ ∂(μ : MeasureTheory.Measure UnitAddCircle)) =
        ∑ n ∈ ZN, ∫ θ : UnitAddCircle, @AddCircle.fourier 1 (fk k n) θ
          ∂(μ : MeasureTheory.Measure UnitAddCircle) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n ↦ fk k n = 0),
        Finset.sum_eq_zero fun n hn ↦ hμ_eval _ (Finset.mem_filter.mp hn).2, add_zero]
    have hZN_card : ZN.card ≤ (Pk k).roots.toFinset.card :=
      Finset.card_le_card_of_injOn (fun n ↦ (n : ℤ)) (fun n hn ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hPk_ne k),
          Polynomial.IsRoot.def, hPk_eval k n]
        exact (Finset.mem_filter.mp hn).2) (fun a _ b _ h ↦ Int.natCast_inj.mp h)
    have hterm_le : ∀ n ∈ ZN,
        ‖∫ θ : UnitAddCircle, @AddCircle.fourier 1 (fk k n) θ
          ∂(μ : MeasureTheory.Measure UnitAddCircle)‖ ≤ (1 : ℝ) := fun n _ ↦
      (MeasureTheory.norm_integral_le_integral_norm _).trans_eq (by
        simp [AddCircle.fourier_apply, Circle.norm_coe])
    have hsum_norm : ‖∑ n ∈ ZN, ∫ θ : UnitAddCircle, @AddCircle.fourier 1 (fk k n) θ
        ∂(μ : MeasureTheory.Measure UnitAddCircle)‖ ≤ C :=
      (norm_sum_le _ _).trans (((Finset.sum_le_sum hterm_le).trans_eq (by simp)).trans
        (Nat.cast_le.mpr hZN_card))
    rw [hsum_split]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ ZN, ∫ θ : UnitAddCircle, @AddCircle.fourier 1 (fk k n) θ
          ∂(μ : MeasureTheory.Measure UnitAddCircle)‖
        ≤ (N : ℝ)⁻¹ * C := by gcongr
      _ = C * (1 / (N : ℝ)) := by ring
  let ratCircle : Set UnitAddCircle := Set.range (fun q : ℚ ↦ ((q : ℝ) : UnitAddCircle))
  classical
  let limF : ℕ → UnitAddCircle → ℂ := fun k θ ↦
    if h : ∃ q : ℚ, ((q : ℝ) : UnitAddCircle) = θ then
      (h.choose.den : ℂ)⁻¹ * ∑ j ∈ Finset.range h.choose.den, @AddCircle.fourier 1 (fk k j) θ
    else 0
  have hlimF_norm : ∀ k : ℕ, ∀ θ : UnitAddCircle, ‖limF k θ‖ ≤ 1 := fun k θ ↦ by
    dsimp only [limF]; split_ifs with h
    · rw [norm_mul, norm_inv, Complex.norm_natCast,
        inv_mul_le_iff₀ (Nat.cast_pos.mpr h.choose.den_pos), mul_one]
      exact (norm_sum_le _ _).trans_eq (by simp [AddCircle.fourier_apply, Circle.norm_coe])
    · simp
  have havgF_lim : ∀ k : ℕ, ∀ θ : UnitAddCircle,
      Filter.Tendsto (fun N : ℕ ↦ avgF k N θ) Filter.atTop (nhds (limF k θ)) := fun k θ ↦ by
    dsimp only [limF]; split_ifs with h
    · set q : ℚ := h.choose; rw [← h.choose_spec]
      refine tendsto_avg_Icc_of_periodic
        (fun n ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe]) q.den_pos fun n ↦ ?_
      have h1 := fourier_one_coe_rat_eq_one_of_dvd q (a := fk k (n + q.den) - fk k n) (by
        have hd' := Polynomial.sub_dvd_eval_sub ((n + q.den : ℕ) : ℤ) (n : ℤ) (Pk k)
        rw [show ((n + q.den : ℕ) : ℤ) - (n : ℤ) = (q.den : ℤ) by push_cast; ring,
          hPk_eval, hPk_eval] at hd'; exact hd')
      calc @AddCircle.fourier 1 (fk k (n + q.den)) ((q : ℝ) : UnitAddCircle)
          = @AddCircle.fourier 1 ((fk k (n + q.den) - fk k n) +
              fk k n) ((q : ℝ) : UnitAddCircle) := by
              rw [sub_add_cancel]
        _ = @AddCircle.fourier 1 (fk k (n + q.den) - fk k n) ((q : ℝ) : UnitAddCircle) *
              @AddCircle.fourier 1 (fk k n) ((q : ℝ) : UnitAddCircle) := AddCircle.fourier_add
        _ = @AddCircle.fourier 1 (fk k n) ((q : ℝ) : UnitAddCircle) := by rw [h1, one_mul]
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hx_irr : Irrational x := fun hnot ↦ by obtain ⟨q, rfl⟩ := hnot; exact h ⟨q, rfl⟩
      exact tendsto_avg_fourier_irrational hdeg k.factorial (Nat.factorial_pos k) (xk k) hx_irr
  have hint_limF : ∀ k : ℕ,
      ∫ θ : UnitAddCircle, limF k θ ∂(μ : MeasureTheory.Measure UnitAddCircle) = 0 := fun k ↦
    tendsto_nhds_unique (MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (μ : MeasureTheory.Measure UnitAddCircle)) (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by dsimp only [avgF]; fun_prop : Continuous (avgF k N)).aestronglyMeasurable)
      (MeasureTheory.integrable_const 1)
      (fun N ↦ Filter.Eventually.of_forall (havgF_norm k N))
      (Filter.Eventually.of_forall (havgF_lim k))) (hint_avgF k)
  have hmeas_limF : ∀ k : ℕ,
      MeasureTheory.AEStronglyMeasurable (limF k) (μ : MeasureTheory.Measure UnitAddCircle) :=
    fun k ↦ aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ (by dsimp only [avgF]; fun_prop : Continuous (avgF k N)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (havgF_lim k))
  have hlim_rat : ∀ θ : UnitAddCircle,
      Filter.Tendsto (fun k : ℕ ↦ limF k θ) Filter.atTop
        (nhds (ratCircle.indicator (fun _ ↦ (1 : ℂ)) θ)) := fun θ ↦ by
    dsimp only [limF]
    split_ifs with hex
    · rw [Set.indicator_of_mem hex]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop hex.choose.den] with k hk
      have hterm1 : ∀ j : ℕ, @AddCircle.fourier 1 (fk k j) θ = 1 := fun j ↦ by
        rw [← hex.choose_spec]
        exact fourier_one_coe_rat_eq_one_of_dvd hex.choose
          (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hex.choose.den_pos hk))
            (hfk_dvd k j))
      simp_rw [hterm1]
      simp [Nat.cast_ne_zero.mpr hex.choose.den_nz]
    · rw [Set.indicator_of_notMem hex]; exact tendsto_const_nhds
  have hind_zero : ∫ θ : UnitAddCircle, ratCircle.indicator (fun _ ↦ (1 : ℂ)) θ
      ∂(μ : MeasureTheory.Measure UnitAddCircle) = 0 :=
    tendsto_nhds_unique (MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (μ : MeasureTheory.Measure UnitAddCircle)) (fun _ ↦ (1 : ℝ))
      hmeas_limF (MeasureTheory.integrable_const 1)
      (fun k ↦ Filter.Eventually.of_forall (hlimF_norm k))
      (Filter.Eventually.of_forall hlim_rat)) (by simp_rw [hint_limF]; exact tendsto_const_nhds)
  have hmeas_rat : MeasurableSet ratCircle := (Set.countable_range _).measurableSet
  rw [MeasureTheory.integral_indicator hmeas_rat, MeasureTheory.setIntegral_const,
    Complex.real_smul, mul_one, Complex.ofReal_eq_zero] at hind_zero
  have hmono : (μ : MeasureTheory.Measure UnitAddCircle).real ({0} : Set UnitAddCircle) ≤
      (μ : MeasureTheory.Measure UnitAddCircle).real ratCircle :=
    MeasureTheory.measureReal_mono (Set.singleton_subset_iff.mpr ⟨0, by simp⟩)
  linarith

/-- **Kamae–Mendès France Theorem**: an integer polynomial $f \in \mathbb{Z}[X]$ with
$\deg f \ge 1$ is intersective if and only if $f$ is everywhere modularly solvable. -/
theorem isIntersective_iff_isEverywhereModSolvable {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) :
    f.IsIntersective ↔ f.IsEverywhereModSolvable :=
  ⟨IsIntersective.isEverywhereModSolvable, IsEverywhereModSolvable.isIntersective hf⟩

/-- Every polynomial of degree at least $1$ with an integer root is intersective. -/
theorem isIntersective_of_eval_eq_zero {f : Polynomial ℤ} (hf : 1 ≤ f.natDegree) {x : ℤ}
    (hx : f.eval x = 0) : f.IsIntersective :=
  (isIntersective_iff_isEverywhereModSolvable hf).mpr fun _ _ ↦ ⟨x, by simp [hx]⟩

/-- Left multiplication by a nonzero polynomial preserves intersectivity. -/
theorem IsIntersective.mul_left {f : Polynomial ℤ} (hf : f.IsIntersective) {g : Polynomial ℤ}
    (hg : g ≠ 0) : (g * f).IsIntersective := by
  have hdeg : 1 ≤ (g * f).natDegree := by
    rw [Polynomial.natDegree_mul hg hf.ne_zero]
    exact le_trans hf.one_le_natDegree (Nat.le_add_left _ _)
  exact (isIntersective_iff_isEverywhereModSolvable hdeg).mpr
    (hf.isEverywhereModSolvable.of_dvd (dvd_mul_left f g))

/-- Right multiplication by a nonzero polynomial preserves intersectivity. -/
theorem IsIntersective.mul_right {f : Polynomial ℤ} (hf : f.IsIntersective) {g : Polynomial ℤ}
    (hg : g ≠ 0) : (f * g).IsIntersective := by rw [mul_comm]; exact hf.mul_left hg

/-- A nonzero multiple of an intersective polynomial is intersective. -/
theorem IsIntersective.of_dvd {f g : Polynomial ℤ} (hg : g.IsIntersective) (hdvd : g ∣ f)
    (hf : f ≠ 0) : f.IsIntersective := by
  rcases hdvd with ⟨h, rfl⟩; exact hg.mul_right (right_ne_zero_of_mul hf)

/-! ### Section 3: Minimal Intersectivity Equivalences and Irreducible-Factor Criteria -/

/-- Every minimally intersective integer polynomial is primitive. -/
theorem IsMinimallyIntersective.isPrimitive {f : Polynomial ℤ} (hf : f.IsMinimallyIntersective) :
    f.IsPrimitive := by
  rcases hf with ⟨hf_int, _, hmin⟩
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro r hr
  rcases hr with ⟨g, rfl⟩
  have hf_ne : C r * g ≠ 0 := hf_int.ne_zero
  have hr_ne : r ≠ 0 := fun h ↦ by simp [h] at hf_ne
  have hg_deg : g.natDegree = (C r * g).natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hr_ne) (right_ne_zero_of_mul hf_ne),
      Polynomial.natDegree_C, zero_add]
  have hg_mod : g.IsEverywhereModSolvable := fun m hm ↦ by
    obtain ⟨x, q, hq⟩ := hf_int.isEverywhereModSolvable (m * r.natAbs)
      (by nlinarith [Int.natAbs_pos.mpr hr_ne])
    rw [eval_mul, eval_C] at hq
    rcases Int.natAbs_eq r with hpos | hneg
    · exact ⟨x, q, mul_left_cancel₀ hr_ne (by
        calc r * g.eval x = ((m : ℤ) * (r.natAbs : ℤ)) * q := hq
          _ = r * ((m : ℤ) * q) := by rw [← hpos]; ring)⟩
    · exact ⟨x, -q, mul_left_cancel₀ hr_ne (by
        calc r * g.eval x = ((m : ℤ) * (r.natAbs : ℤ)) * q := hq
          _ = r * ((m : ℤ) * (-q)) := by rw [show (r.natAbs : ℤ) = -r by omega]; ring)⟩
  have hg_int : g.IsIntersective :=
    (isIntersective_iff_isEverywhereModSolvable (hg_deg ▸ hf_int.one_le_natDegree)).mpr hg_mod
  obtain ⟨q, hq⟩ : C r * g ∣ g := by_contra fun hndvd ↦ hmin g ⟨C r, mul_comm _ _⟩ hndvd hg_int
  exact Polynomial.isUnit_C.mp (isUnit_iff_exists_inv.mpr ⟨q, mul_left_cancel₀
    (right_ne_zero_of_mul hf_ne) (by calc g * (C r * q) = (C r * g) * q := by ring
      _ = g * 1 := by rw [← hq, mul_one])⟩)

/-- For any nonzero $f \in \mathbb{Z}[X]$, minimal intersectivity is equivalent to being primitive,
intersective, having no rational root, and having no proper-degree intersective divisor. -/
theorem isMinimallyIntersective_iff_natDegree_lt {f : Polynomial ℤ} (hf : f ≠ 0) :
    f.IsMinimallyIntersective ↔
      f.IsPrimitive ∧ f.IsIntersective ∧ ¬ f.HasRationalRoot ∧
        ∀ g : Polynomial ℤ, g ∣ f → g.natDegree < f.natDegree → ¬ g.IsIntersective := by
  refine ⟨fun hmin ↦ ⟨hmin.isPrimitive, hmin.1, hmin.2.1, fun g hg hlt ↦
      hmin.2.2 g hg (Polynomial.not_dvd_of_natDegree_lt
        (by rintro rfl; exact hf (zero_dvd_iff.mp hg)) hlt)⟩, ?_⟩
  rintro ⟨hprim, hint, hrat, hlt⟩
  refine ⟨hint, hrat, fun g hg hndvd ↦ ?_⟩
  rcases hg with ⟨h, rfl⟩
  have hh_deg : 1 ≤ h.natDegree := by
    by_contra! h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : h.natDegree = 0)
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim c ⟨g, by rw [hc, mul_comm]⟩)
    exact hndvd ⟨(u⁻¹ : (Polynomial ℤ)ˣ), by rw [← hc, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
  exact hlt g ⟨h, rfl⟩ (by rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hf)
    (right_ne_zero_of_mul hf)]; omega)

/-- If a primitive polynomial $f = \prod_{i \in s} g_i \in \mathbb{Z}[X]$ is factored into
polynomials that are irreducible over $\mathbb{Q}$, then $f$ is minimally intersective if and only
if $f$ is intersective, has no rational root, and removing any single factor $g_r$ ($r \in s$)
yields a non-intersective polynomial. -/
theorem isMinimallyIntersective_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → Polynomial ℤ) (hprim : (∏ i ∈ s, g i).IsPrimitive)
    (hirr : ∀ i ∈ s, Irreducible ((g i).map (Int.castRingHom ℚ))) :
    (∏ i ∈ s, g i).IsMinimallyIntersective ↔
      (∏ i ∈ s, g i).IsIntersective ∧ ¬ (∏ i ∈ s, g i).HasRationalRoot ∧
        ∀ r ∈ s, ¬ (∏ i ∈ s.erase r, g i).IsIntersective := by
  constructor
  · rintro ⟨hint, hrat, hmin⟩
    refine ⟨hint, hrat, fun r hr ↦ hmin _
      ⟨g r, by rw [mul_comm]; exact (Finset.mul_prod_erase s g hr).symm⟩ fun hdiv ↦ ?_⟩
    have hmap := Polynomial.map_dvd (Int.castRingHom ℚ) hdiv
    rw [Polynomial.map_prod, Polynomial.map_prod] at hmap
    have hr_deg : 1 ≤ ((g r).map (Int.castRingHom ℚ)).natDegree := (hirr r hr).natDegree_pos
    have hne0 : (∏ i ∈ s.erase r, (g i).map (Int.castRingHom ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hirr i (Finset.mem_of_mem_erase hi)).ne_zero
    exact Polynomial.not_dvd_of_natDegree_lt hne0 (by
      rw [← Finset.mul_prod_erase s _ hr, Polynomial.natDegree_mul (hirr r hr).ne_zero hne0]
      omega) hmap
  · rintro ⟨hint, hrat, hsub⟩
    refine ⟨hint, hrat, fun d hdvd hndvd hd_int ↦ ?_⟩
    have hd_prim : d.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim r (hr.trans hdvd)
    have hd_map : d.map (Int.castRingHom ℚ) ∣ ∏ i ∈ s, (g i).map (Int.castRingHom ℚ) := by
      simpa [Polynomial.map_prod] using Polynomial.map_dvd (Int.castRingHom ℚ) hdvd
    have hndvd_map : ¬ (∏ i ∈ s, (g i).map (Int.castRingHom ℚ)) ∣ d.map (Int.castRingHom ℚ) :=
      fun hq ↦ hndvd ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr
        (by simpa [Polynomial.map_prod] using hq))
    have hex_erase : ∀ (t : Finset ι), (∀ i ∈ t, Irreducible ((g i).map (Int.castRingHom ℚ))) →
        ∀ {q : Polynomial ℚ}, q ∣ ∏ i ∈ t, (g i).map (Int.castRingHom ℚ) →
          ¬ (∏ i ∈ t, (g i).map (Int.castRingHom ℚ)) ∣ q →
          ∃ r ∈ t, q ∣ ∏ i ∈ t.erase r, (g i).map (Int.castRingHom ℚ) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => intro q _ hnq; exfalso; exact hnq (by simp)
      | insert a t ha ih =>
        intro q hq hnq; rw [Finset.prod_insert ha] at hq hnq
        have ha_irr : Irreducible ((g a).map (Int.castRingHom ℚ)) :=
          ht a (Finset.mem_insert_self a t)
        by_cases hpa : (g a).map (Int.castRingHom ℚ) ∣ q
        · rcases hpa with ⟨q', rfl⟩
          obtain ⟨r, hr_mem, hr_dvd⟩ := ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
            ((mul_dvd_mul_iff_left ha_irr.ne_zero).mp hq) (fun h ↦ hnq (mul_dvd_mul_left _ h))
          have hne : a ≠ r := fun h ↦ ha (h ▸ hr_mem)
          refine ⟨r, Finset.mem_insert_of_mem hr_mem, ?_⟩
          rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
          exact mul_dvd_mul_left _ hr_dvd
        · refine ⟨a, Finset.mem_insert_self a t, ?_⟩; rw [Finset.erase_insert ha]
          exact (ha_irr.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left hq
    obtain ⟨r, hr_mem, hr_dvd⟩ := hex_erase s hirr hd_map hndvd_map
    have hd_dvd_erase : d ∣ ∏ i ∈ s.erase r, g i :=
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hd_prim).mpr
        (by simpa [Polynomial.map_prod] using hr_dvd)
    have herase_ne : ∏ i ∈ s.erase r, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi hi0 ↦ by
      have hir := hirr i (Finset.mem_of_mem_erase hi); rw [hi0, Polynomial.map_zero] at hir
      exact hir.ne_zero rfl
    exact hsub r hr_mem (hd_int.of_dvd hd_dvd_erase herase_ne)

/-- Monic-factor quotient version of `Polynomial.isMinimallyIntersective_prod_iff` using
`Polynomial.divByMonic` (`/ₘ`). -/
theorem isMinimallyIntersective_prod_divByMonic_iff {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial ℤ) (hmonic : ∀ i ∈ s, (g i).Monic)
    (hirr : ∀ i ∈ s, Irreducible ((g i).map (Int.castRingHom ℚ))) :
    (∏ i ∈ s, g i).IsMinimallyIntersective ↔
      (∏ i ∈ s, g i).IsIntersective ∧ ¬ (∏ i ∈ s, g i).HasRationalRoot ∧
        ∀ r ∈ s, ¬ ((∏ i ∈ s, g i) /ₘ g r).IsIntersective := by
  classical
  rw [isMinimallyIntersective_prod_iff s g (monic_prod_of_monic s g hmonic).isPrimitive hirr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ ?_
  rw [← Finset.mul_prod_erase s g hr, Polynomial.mul_divByMonic_cancel_left _ (hmonic r hr)]

/-- An integer polynomial of degree $1 \le \deg g \le 3$ with no rational root is irreducible over
$\mathbb{Q}$. -/
theorem irreducible_map_rat_of_natDegree_le_three_of_not_hasRationalRoot {g : Polynomial ℤ}
    (hg1 : 1 ≤ g.natDegree) (hg3 : g.natDegree ≤ 3) (hroot : ¬ g.HasRationalRoot) :
    Irreducible (g.map (Int.castRingHom ℚ)) := by
  have hdeg : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  exact Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    fun q hq ↦ hroot ⟨q, by simpa [Polynomial.IsRoot.def] using hq⟩

/-! ### Section 4: Concrete Witnesses -/

/-- The square polynomial $X^2 \in \mathbb{Z}[X]$ is intersective (Sárközy–Furstenberg theorem). -/
theorem isIntersective_X_sq : (X ^ 2 : Polynomial ℤ).IsIntersective := by
  have hdeg : (X ^ 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
  exact isIntersective_of_eval_eq_zero (by omega) (x := 0) (by simp)

/-- $X^2 \in \mathbb{Z}[X]$ is not minimally intersective since it admits the rational root $0$. -/
theorem not_isMinimallyIntersective_X_sq : ¬ (X ^ 2 : Polynomial ℤ).IsMinimallyIntersective :=
  fun h ↦ h.2.1 (hasRationalRoot_of_eval_eq_zero (x := 0) (by simp))

/-- $X^2 - 2 \in \mathbb{Z}[X]$ is not intersective, obstructed modulo $3$. -/
theorem not_isIntersective_X_sq_sub_two : ¬ (X ^ 2 - C 2 : Polynomial ℤ).IsIntersective := by
  refine not_isIntersective_of_not_isModSolvable ⟨3, by norm_num, fun x hx ↦ ?_⟩
  have hz : (x : ZMod 3) ^ 2 - 2 = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((X ^ 2 - C 2 : Polynomial ℤ).eval x) 3).mpr hx
  revert hz; generalize (x : ZMod 3) = z; revert z; decide

private lemma hensel_lift_sq_odd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha_cop : ¬ p ∣ a) (hmod : ∃ x₀ : ℤ, (p : ℤ) ∣ x₀ ^ 2 - (a : ℤ)) :
    ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - (a : ℤ) := by
  suffices h : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - (a : ℤ) ∧ ¬ (p : ℤ) ∣ x from
    fun k hk ↦ let ⟨x, hx, _⟩ := h k hk; ⟨x, hx⟩
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with hk1 | hk_gt
    · obtain rfl : k = 0 := by omega
      obtain ⟨x₀, hx₀⟩ := hmod
      refine ⟨x₀, by simpa using hx₀, fun hpx ↦ ha_cop (Int.natCast_dvd_natCast.mp ?_)⟩
      have hsq : (p : ℤ) ∣ x₀ ^ 2 := dvd_pow hpx (by decide : (2 : ℕ) ≠ 0)
      simpa using dvd_sub hsq hx₀
    · obtain ⟨xk, ⟨c, hck⟩, hpk_not⟩ := ih (by omega)
      have h2_not : ¬ (p : ℤ) ∣ 2 * xk := fun hd ↦ by
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with h2 | hx
        · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
            (Int.natCast_dvd_natCast.mp h2) |>.resolve_left hp.ne_one)
        · exact hpk_not hx
      have hu : IsUnit ((2 * xk : ℤ) : ZMod p) := by
        have : Fact p.Prime := ⟨hp⟩
        exact Ne.isUnit fun hz ↦
          h2_not ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * xk) p).mp (by simpa using hz))
      obtain ⟨t_mod, ht_mod⟩ := ZMod.intCast_surjective (-(c : ZMod p) * ((2 * xk : ℤ) : ZMod p)⁻¹)
      have ht_dvd : (p : ℤ) ∣ 2 * xk * t_mod + c := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp; push_cast; rw [ht_mod]
        have hinv := ZMod.mul_inv_of_unit _ hu
        calc (2 : ZMod p) * (xk : ZMod p) * (-(c : ZMod p) * ((2 * xk : ℤ) : ZMod p)⁻¹) +
              (c : ZMod p)
            = -(c : ZMod p) * (((2 * xk : ℤ) : ZMod p) * ((2 * xk : ℤ) : ZMod p)⁻¹) +
                (c : ZMod p) := by push_cast; ring
          _ = 0 := by rw [hinv, mul_one, neg_add_cancel]
      refine ⟨xk + t_mod * ((p ^ k : ℕ) : ℤ), ?_, fun hpd ↦ hpk_not ?_⟩
      · rcases ht_dvd with ⟨d, hd⟩
        obtain ⟨r, hr⟩ := pow_dvd_pow (p : ℤ) (by omega : k + 1 ≤ 2 * k)
        refine ⟨d + t_mod ^ 2 * r, ?_⟩
        rw [show (xk + t_mod * ((p ^ k : ℕ) : ℤ)) ^ 2 - (a : ℤ) =
            (xk ^ 2 - (a : ℤ)) + 2 * xk * t_mod * ((p ^ k : ℕ) : ℤ) +
              t_mod ^ 2 * ((p : ℤ) ^ (2 * k)) by push_cast; ring, hck, hr]
        push_cast
        calc ((p : ℤ) ^ k) * c + 2 * xk * t_mod * ((p : ℤ) ^ k) +
              t_mod ^ 2 * ((p : ℤ) ^ (k + 1) * r)
            = ((p : ℤ) ^ k) * (2 * xk * t_mod + c) + ((p : ℤ) ^ (k + 1)) * (t_mod ^ 2 * r) := by
                ring
          _ = ((p : ℤ) ^ (k + 1)) * (d + t_mod ^ 2 * r) := by rw [hd, pow_succ']; ring
      · have hpk_dvd : (p : ℤ) ∣ t_mod * ((p ^ k : ℕ) : ℤ) :=
          dvd_mul_of_dvd_right (by push_cast; exact dvd_pow_self _ (by omega)) t_mod
        simpa using dvd_sub hpd hpk_dvd

private lemma hensel_lift_sq_seventeen_two :
    ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ x ^ 2 - 17 := by
  have hge3 : ∀ k : ℕ, 3 ≤ k → ∃ x : ℤ, ((2 ^ k : ℕ) : ℤ) ∣ x ^ 2 - 17 ∧ ¬ (2 : ℤ) ∣ x := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with hk3 | hk_gt
      · obtain rfl : k = 2 := by omega
        exact ⟨1, ⟨-2, by norm_num⟩, by omega⟩
      · obtain ⟨xk, ⟨c, hck⟩, hodd⟩ := ih (by omega)
        by_cases hc : (2 : ℤ) ∣ c
        · rcases hc with ⟨d, rfl⟩
          exact ⟨xk, ⟨d, by rw [hck]; push_cast; rw [pow_succ']; ring⟩, hodd⟩
        · obtain ⟨d, hd⟩ : (2 : ℤ) ∣ c + xk := by omega
          refine ⟨xk + ((2 ^ (k - 1) : ℕ) : ℤ), ?_, fun h2n ↦ hodd ?_⟩
          · obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ 2 * (k - 1))
            refine ⟨d + r, ?_⟩
            have hpow : (2 : ℤ) ^ (2 * (k - 1)) = ((2 : ℤ) ^ (k - 1)) ^ 2 := by
              rw [← pow_mul, mul_comm]
            have h2k_eq : 2 * ((2 : ℤ) ^ (k - 1)) = (2 : ℤ) ^ k := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [show (xk + ((2 ^ (k - 1) : ℕ) : ℤ)) ^ 2 - 17 =
                (xk ^ 2 - 17) + 2 * xk * ((2 ^ (k - 1) : ℕ) : ℤ) + ((2 : ℤ) ^ (2 * (k - 1))) by
              push_cast; rw [hpow]; ring, hck, hr]
            push_cast
            calc (2 : ℤ) ^ k * c + 2 * xk * (2 : ℤ) ^ (k - 1) + (2 : ℤ) ^ (k + 1) * r
                = (2 : ℤ) ^ k * c + xk * (2 * (2 : ℤ) ^ (k - 1)) + (2 : ℤ) ^ (k + 1) * r := by ring
              _ = (2 : ℤ) ^ k * (c + xk) + (2 : ℤ) ^ (k + 1) * r := by rw [h2k_eq]; ring
              _ = (2 : ℤ) ^ (k + 1) * (d + r) := by rw [hd, pow_succ']; ring
          · have hd2 : (2 : ℤ) ∣ ((2 ^ (k - 1) : ℕ) : ℤ) := by
              push_cast; exact dvd_pow_self _ (by omega)
            simpa using dvd_sub h2n hd2
  intro k hk; rcases le_or_gt 3 k with h3 | hlt3
  · exact let ⟨x, hx, _⟩ := hge3 k h3; ⟨x, hx⟩
  · exact let ⟨x, hx, _⟩ := hge3 3 le_rfl
    ⟨x, dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))) hx⟩

private lemma hensel_lift_of_legendreSym_eq_one {p a k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (ha : ¬ p ∣ a) (hleg : legendreSym p (a : ℤ) = 1) :
    ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - (a : ℤ) := by
  have hp : p.Prime := Fact.out
  have hnz : ((a : ℤ) : ZMod p) ≠ 0 := fun h ↦
    ha (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
  obtain ⟨z, hz⟩ := (legendreSym.eq_one_iff p hnz).mp hleg
  obtain ⟨x₀, rfl⟩ := ZMod.intCast_surjective z
  have hz' : (a : ZMod p) = (x₀ : ZMod p) * (x₀ : ZMod p) := by simpa using hz
  have hx0 : (p : ℤ) ∣ x₀ ^ 2 - (a : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    push_cast; rw [pow_two, ← hz', sub_self])
  exact hensel_lift_sq_odd hp hp2 ha ⟨x₀, hx0⟩ k hk

private lemma not_isSquare_int_of_bounds {d : ℤ} {B : ℕ} (hd : d < (B : ℤ) ^ 2)
    (hnot : ∀ k : ℤ, -(B : ℤ) ≤ k → k ≤ (B : ℤ) → k ^ 2 ≠ d) : ¬ IsSquare d := by
  rintro ⟨k, hk⟩
  exact hnot k (by nlinarith [sq k]) (by nlinarith [sq k]) (by linarith [sq k])

/-- The classical Berend–Bilu sextic $(X^2 - 13)(X^2 - 17)(X^2 - 221) \in \mathbb{Z}[X]$ is
minimally intersective. -/
theorem isMinimallyIntersective_berendBilu_example :
    ((X ^ 2 - C 13) * (X ^ 2 - C 17) * (X ^ 2 - C 221) : Polynomial ℤ).IsMinimallyIntersective := by
  let g : Fin 3 → Polynomial ℤ := fun i ↦
    match i with
    | 0 => X ^ 2 - C 13
    | 1 => X ^ 2 - C 17
    | 2 => X ^ 2 - C 221
  have hprod : ((X ^ 2 - C 13) * (X ^ 2 - C 17) * (X ^ 2 - C 221) : Polynomial ℤ) =
      ∏ i ∈ (Finset.univ : Finset (Fin 3)), g i := by
    rw [Fin.prod_univ_three]
  rw [hprod]
  have hmonic : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (g i).Monic := fun i _ ↦ by
    fin_cases i <;> dsimp [g] <;> monicity!
  have hdeg2 : ∀ i : Fin 3, (g i).natDegree = 2 := fun i ↦ by
    fin_cases i <;> dsimp [g] <;> compute_degree!
  have hno_rat : ∀ i : Fin 3, ¬ (g i).HasRationalRoot := fun i ↦ by
    fin_cases i <;> dsimp [g] <;> rw [hasRationalRoot_X_sq_sub_iff]
    · exact not_isSquare_int_of_bounds (B := 4) (by norm_num)
        (fun k hk1 hk2 ↦ by interval_cases k <;> norm_num)
    · exact not_isSquare_int_of_bounds (B := 5) (by norm_num)
        (fun k hk1 hk2 ↦ by interval_cases k <;> norm_num)
    · exact not_isSquare_int_of_bounds (B := 15) (by norm_num)
        (fun k hk1 hk2 ↦ by interval_cases k <;> norm_num)
  have hirr : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Irreducible ((g i).map (Int.castRingHom ℚ)) :=
    fun i _ ↦ irreducible_map_rat_of_natDegree_le_three_of_not_hasRationalRoot
      (by rw [hdeg2]; norm_num) (by rw [hdeg2]; norm_num) (hno_rat i)
  rw [isMinimallyIntersective_prod_iff Finset.univ g
    (monic_prod_of_monic Finset.univ g hmonic).isPrimitive hirr]
  refine ⟨?_, ?_, ?_⟩
  · have hdeg6 :
        ((X ^ 2 - C 13) * (X ^ 2 - C 17) * (X ^ 2 - C 221) : Polynomial ℤ).natDegree = 6 := by
      compute_degree!
    rw [isIntersective_iff_isEverywhereModSolvable (by rw [← hprod, hdeg6]; norm_num),
      isEverywhereModSolvable_iff_forall_prime_pow]
    intro p k hp hk
    have heval (x : ℤ) : (∏ i ∈ (Finset.univ : Finset (Fin 3)), g i).eval x =
        (x ^ 2 - 13) * (x ^ 2 - 17) * (x ^ 2 - 221) := by rw [← hprod]; simp
    have lift_13 (x : ℤ) (hx : ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - 13) :
        ((p ^ k : ℕ) : ℤ) ∣ (∏ i ∈ (Finset.univ : Finset (Fin 3)), g i).eval x := by
      rw [heval]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _
    have lift_17 (x : ℤ) (hx : ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - 17) :
        ((p ^ k : ℕ) : ℤ) ∣ (∏ i ∈ (Finset.univ : Finset (Fin 3)), g i).eval x := by
      rw [heval]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _
    have lift_221 (x : ℤ) (hx : ((p ^ k : ℕ) : ℤ) ∣ x ^ 2 - 221) :
        ((p ^ k : ℕ) : ℤ) ∣ (∏ i ∈ (Finset.univ : Finset (Fin 3)), g i).eval x := by
      rw [heval]; exact dvd_mul_of_dvd_right hx _
    by_cases hp2 : p = 2
    · subst hp2; exact let ⟨x, hx⟩ := hensel_lift_sq_seventeen_two k hk; ⟨x, lift_17 x hx⟩
    · by_cases hp13 : p = 13
      · subst hp13
        exact let ⟨x, hx⟩ := hensel_lift_sq_odd (a := 17) hp hp2 (by decide) ⟨2, by norm_num⟩ k hk
        ⟨x, lift_17 x hx⟩
      · by_cases hp17 : p = 17
        · subst hp17
          exact let ⟨x, hx⟩ := hensel_lift_sq_odd (a := 13) hp hp2 (by decide) ⟨8, by norm_num⟩ k hk
          ⟨x, lift_13 x hx⟩
        · have : Fact p.Prime := ⟨hp⟩
          have hnot13 : ¬ p ∣ 13 := fun h ↦
            hp13 ((Nat.dvd_prime (by decide)).mp h |>.resolve_left hp.ne_one)
          have hnot17 : ¬ p ∣ 17 := fun h ↦
            hp17 ((Nat.dvd_prime (by decide)).mp h |>.resolve_left hp.ne_one)
          have hnot221 : ¬ p ∣ 221 := fun h ↦ by
            rw [show (221 : ℕ) = 13 * 17 by norm_num] at h
            exact (hp.dvd_mul.mp h).elim hnot13 hnot17
          have hleg_cases (a : ℕ) (ha : ¬ p ∣ a) :
              legendreSym p (a : ℤ) = 1 ∨ legendreSym p (a : ℤ) = -1 := by
            have hnz : ((a : ℤ) : ZMod p) ≠ 0 := fun h ↦
              ha (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
            have := legendreSym.sq_one p hnz
            rcases mul_eq_zero.mp (by linarith :
                (legendreSym p (a : ℤ) - 1) * (legendreSym p (a : ℤ) + 1) = 0)
              with h1 | h1 <;> [left; right] <;> linarith
          have hmul : legendreSym p 13 * legendreSym p 17 = legendreSym p 221 := by
            rw [show (221 : ℤ) = 13 * 17 by norm_num, legendreSym.mul]
          have hone : legendreSym p 13 = 1 ∨ legendreSym p 17 = 1 ∨ legendreSym p 221 = 1 := by
            rcases hleg_cases 13 hnot13 with h13 | h13 <;>
              rcases hleg_cases 17 hnot17 with h17 | h17
            · exact Or.inl h13
            · exact Or.inl h13
            · exact Or.inr (Or.inl h17)
            · right; right; rw [← hmul]; norm_num at h13 h17 ⊢; rw [h13, h17]; norm_num
          rcases hone with h13 | h17 | h221
          · exact let ⟨x, hx⟩ := hensel_lift_of_legendreSym_eq_one (a := 13) hp2 hk hnot13 h13
            ⟨x, lift_13 x hx⟩
          · exact let ⟨x, hx⟩ := hensel_lift_of_legendreSym_eq_one (a := 17) hp2 hk hnot17 h17
            ⟨x, lift_17 x hx⟩
          · exact let ⟨x, hx⟩ := hensel_lift_of_legendreSym_eq_one (a := 221) hp2 hk hnot221 h221
            ⟨x, lift_221 x hx⟩
  · rw [← hprod, hasRationalRoot_mul_iff, hasRationalRoot_mul_iff]
    rintro ((h | h) | h); exacts [hno_rat 0 h, hno_rat 1 h, hno_rat 2 h]
  · intro r _; fin_cases r
    · refine not_isIntersective_of_not_isModSolvable ⟨3, by norm_num, fun x hx ↦ ?_⟩
      change (3 : ℤ) ∣ (∏ i ∈ Finset.univ.erase (0 : Fin 3), g i).eval x at hx
      rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)] at hx
      have hev : (g 1 * g 2).eval x = (x ^ 2 - 17) * (x ^ 2 - 221) := by simp [g]
      rw [hev] at hx
      have hz : ((x : ZMod 3) ^ 2 - 17) * ((x : ZMod 3) ^ 2 - 221) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x ^ 2 - 17) * (x ^ 2 - 221)) 3).mpr hx
      revert hz; generalize (x : ZMod 3) = z; revert z; decide
    · refine not_isIntersective_of_not_isModSolvable ⟨19, by norm_num, fun x hx ↦ ?_⟩
      change (19 : ℤ) ∣ (∏ i ∈ Finset.univ.erase (1 : Fin 3), g i).eval x at hx
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)] at hx
      have hev : (g 0 * g 2).eval x = (x ^ 2 - 13) * (x ^ 2 - 221) := by simp [g]
      rw [hev] at hx
      have hz : ((x : ZMod 19) ^ 2 - 13) * ((x : ZMod 19) ^ 2 - 221) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x ^ 2 - 13) * (x ^ 2 - 221)) 19).mpr hx
      revert hz; generalize (x : ZMod 19) = z; revert z; decide
    · refine not_isIntersective_of_not_isModSolvable ⟨5, by norm_num, fun x hx ↦ ?_⟩
      change (5 : ℤ) ∣ (∏ i ∈ Finset.univ.erase (2 : Fin 3), g i).eval x at hx
      rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)] at hx
      have hev : (g 0 * g 1).eval x = (x ^ 2 - 13) * (x ^ 2 - 17) := by simp [g]
      rw [hev] at hx
      have hz : ((x : ZMod 5) ^ 2 - 13) * ((x : ZMod 5) ^ 2 - 17) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((x ^ 2 - 13) * (x ^ 2 - 17)) 5).mpr hx
      revert hz; generalize (x : ZMod 5) = z; revert z; decide

/-- Non-vacuity witness: there exists a minimally intersective polynomial in $\mathbb{Z}[X]$. -/
theorem exists_isMinimallyIntersective : ∃ f : Polynomial ℤ, f.IsMinimallyIntersective :=
  ⟨_, isMinimallyIntersective_berendBilu_example⟩

end Polynomial
