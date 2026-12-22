module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Circuit.Barrington
public import PaperLib.Computability.Circuit.TorusPolynomial
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Algebra.Polynomial.ModulusAmplification
import PaperLib.NumberTheory.Padics.KummerLucas

/-!
# Polylogarithmic Torus Polynomial Approximations for Conjunction and `ACC⁰`

This module proves polylogarithmic upper bounds on the torus approximation degree of conjunction
and constant-depth modular Boolean circuits (`ACC⁰`) under standard Lean axioms:

1. Converting Razborov's seeded binary-field disjunction polynomials into torus polynomials via
   Beigel–Tarui modulus amplification yields `torusDegree ε (andBool n) ≤ 10 · (log₂ (n / ε))²`
   for all `n ≥ 1` and `0 < ε < 1 / 4`.
2. Telescoping torus collapse of prime-modulus polynomial towers yields the theorem of Bhrushundi,
   Hosseini, Lovett, and Rao (ITCS 2019) that every Boolean function family in `ACC⁰` has
   polylogarithmic torus approximation degree for arbitrary inverse-polynomial error
   `ε ≥ 1 / n ^ k`, together with Barrington's conjecture `MAJORITY ∉ ACC⁰` and its reduction to
   super-polylogarithmic torus degree lower bounds for `MAJORITY`.

## Main definitions

* `PaperLib.TorusPolynomial.andBool`: the `n`-bit conjunction Boolean function.
* `PaperLib.TorusPolynomial.majorityBool`: the `n`-bit majority Boolean function.
* `PaperLib.TorusPolynomial.BarringtonConjecture`: Barrington's conjecture `MAJORITY ∉ ACC⁰`.

## Main results

* `PaperLib.TorusPolynomial.torusDegree_andBool_le_of_pow`,
  `PaperLib.TorusPolynomial.torusDegree_andBool_le_logb_sq`: `O(log₂²(n / ε))` torus degree upper
  bound for `n`-bit conjunction.
* `PaperLib.TorusPolynomial.torusDegree_circuit_le`: explicit torus degree upper bound for a single
  modular circuit `C : BooleanCircuit.ModCircuit (Fin n) m` at error `2 ^ (-e)`.
* `PaperLib.TorusPolynomial.exists_polylog_torusDegree_of_mem_ACC0`: every Boolean function family
  in `ACC⁰` has polylogarithmic torus degree for arbitrary inverse-polynomial error.
* `PaperLib.TorusPolynomial.barringtonConjecture_of_not_polylog`: super-polylogarithmic torus
  degree lower bounds for `MAJORITY` at inverse-polynomial error imply `BarringtonConjecture`.

## References

* A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*, Math. Notes **41** (1987), no. 4, 333–338, doi:10.1007/BF01137685.
* D. A. M. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*, J. Comput. System Sci. **38** (1989), no. 1, 150–164,
  doi:10.1016/0022-0000(89)90037-8.
* R. Beigel and J. Tarui, *On ACC*, Comput. Complexity **4** (1994), 350–366,
  doi:10.1007/BF01263423.
* A. Bhrushundi, K. Hosseini, S. Lovett, and S. Rao, *Torus polynomials: an algebraic approach to
  ACC lower bounds*, in 10th Innovations in Theoretical Computer Science (ITCS 2019), LIPIcs
  **124**, 13:1–13:16, doi:10.4230/LIPIcs.ITCS.2019.13.

## Tags

torus polynomials, ACC0, circuit complexity, Barrington conjecture, probabilistic polynomials
-/

public section

namespace PaperLib

namespace TorusPolynomial

open Finset PaperLib.BooleanFunction PaperLib.ModulusAmplification

/-! ### Low-degree Boolean-cube algebra and binary-field seeded OR test -/

private lemma const_mem_lowDegree {R ι : Type*} [CommRing R] (D : ℕ) (c : R) :
    (fun _ : ι → Bool ↦ c) ∈ lowDegree R ι D := by
  have h : (fun _ : ι → Bool ↦ c) = c • (1 : (ι → Bool) → R) := funext fun _ ↦ by simp
  exact h ▸ Submodule.smul_mem _ c (one_mem_lowDegree D)
private lemma one_sub_mem_lowDegree {R ι : Type*} [CommRing R] {D : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι D) : (1 - f) ∈ lowDegree R ι D :=
  Submodule.sub_mem _ (one_mem_lowDegree D) hf
private lemma comp_not_mem_lowDegree {R ι : Type*} [CommRing R] {D : ℕ} {g : (ι → Bool) → Bool}
    (hg : (fun x ↦ bitVal R (g x)) ∈ lowDegree R ι D) :
    (fun x ↦ bitVal R (!g x)) ∈ lowDegree R ι D := by
  have h : (fun x ↦ bitVal R (!g x)) = 1 - fun x ↦ bitVal R (g x) :=
    funext fun x ↦ by cases hgx : g x <;> simp [hgx, bitVal]
  exact h ▸ one_sub_mem_lowDegree hg
private lemma pow_mem_lowDegree {R ι : Type*} [CommRing R] {D : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι D) (k : ℕ) : (fun x ↦ f x ^ k) ∈ lowDegree R ι (k * D) := by
  induction k with
  | zero => simpa only [pow_zero, zero_mul] using const_mem_lowDegree (R := R) (ι := ι) 0 1
  | succ k ih =>
      have h : (fun x ↦ f x ^ (k + 1)) = (fun x ↦ f x ^ k) * f := funext fun _ ↦ by simp [pow_succ]
      rw [h, Nat.succ_mul]; exact mul_mem_lowDegree ih hf
private lemma polynomial_eval_mem_lowDegree {R ι : Type*} [CommRing R] {D E : ℕ}
    {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι D) {q : Polynomial R} (hq : q.natDegree ≤ E) :
    (fun x ↦ q.eval (f x)) ∈ lowDegree R ι (E * D) := by
  have hsum : (fun x ↦ q.eval (f x)) =
      ∑ j ∈ Finset.range (E + 1), q.coeff j • (fun x ↦ f x ^ j) := by
    funext x; rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]
  rw [hsum]
  exact sum_mem_lowDegree _ fun j hj ↦ Submodule.smul_mem _ _ (lowDegree_mono
    (Nat.mul_le_mul_right D (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_mem_lowDegree hf j))
private lemma comp_mem_lowDegree {R S T : Type*} [CommRing R] {D : ℕ}
    {ψ : (T → Bool) → (S → Bool)} (hψ : ∀ s, (fun x ↦ bitVal R (ψ x s)) ∈ lowDegree R T 1)
    {f : (S → Bool) → R} (hf : f ∈ lowDegree R S D) :
    (fun x ↦ f (ψ x)) ∈ lowDegree R T D := by
  induction hf using Submodule.span_induction with
  | mem _ hg =>
      obtain ⟨U, hU, rfl⟩ := hg
      have heq : (fun x ↦ monomial R U (ψ x)) = ∏ s ∈ U, fun x ↦ bitVal R (ψ x s) :=
        funext fun x ↦ by simp [monomial, Finset.prod_apply]
      exact heq ▸ lowDegree_mono (by simpa using hU) (prod_mem_lowDegree U fun s _ ↦ hψ s)
  | zero => exact (lowDegree R T D).zero_mem
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h
private lemma intCast_mem_lowDegree {T : Type*} {D : ℕ} {g : (T → Bool) → ℤ}
    (hg : g ∈ lowDegree ℤ T D) : (fun v ↦ (g v : ℝ)) ∈ lowDegree ℝ T D := by
  induction hg using Submodule.span_induction with
  | mem _ hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      have heq : (fun v : T → Bool ↦ (monomial ℤ S v : ℝ)) = monomial ℝ S :=
        funext fun v ↦ by simp [monomial_apply]
      exact heq ▸ monomial_mem_lowDegree hS
  | zero => convert (lowDegree ℝ T D).zero_mem using 1; funext v; simp
  | add _ _ _ _ h₁ h₂ =>
      convert Submodule.add_mem _ h₁ h₂ using 1; funext v; exact Int.cast_add _ _
  | smul c _ _ hf =>
      convert Submodule.smul_mem _ (c : ℝ) hf using 1; funext v; simp [smul_eq_mul]
private lemma exists_coeffs_of_mem_lowDegree {T : Type*} [Fintype T] {D : ℕ}
    {c : (T → Bool) → ℤ} (hc : c ∈ lowDegree ℤ T D) :
    ∃ μ : Finset T → ℤ,
      ∀ x, c x = ∑ S ∈ univ.filter (fun S : Finset T ↦ #S ≤ D), μ S * monomial ℤ S x := by
  classical
  induction hc using Submodule.span_induction with
  | mem _ hf =>
      obtain ⟨S, hS, rfl⟩ := hf; have hS' : #S ≤ D := hS
      exact ⟨fun U ↦ if U = S then 1 else 0, fun x ↦ by simp [mem_filter, hS']⟩
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨μ₁, h₁⟩ := ih₁; obtain ⟨μ₂, h₂⟩ := ih₂
      exact ⟨fun S ↦ μ₁ S + μ₂ S, fun x ↦ by simp [h₁ x, h₂ x, add_mul, Finset.sum_add_distrib]⟩
  | smul r _ _ ih =>
      obtain ⟨μ, hμ⟩ := ih
      exact ⟨fun S ↦ r * μ S, fun x ↦ by simp [hμ x, Finset.mul_sum, mul_assoc]⟩

private lemma card_filter_card_le_le_pow {T : Type*} [Fintype T] (D : ℕ) :
    #(univ.filter fun S : Finset T ↦ #S ≤ D) ≤ (Fintype.card T + 1) ^ D := by
  classical
  induction D with
  | zero =>
      have hsub : (univ.filter fun S : Finset T ↦ #S ≤ 0) ⊆ {∅} := fun S hS ↦ by
        simp only [mem_filter, mem_univ, true_and, Nat.le_zero, card_eq_zero] at hS; simp [hS]
      simpa using card_le_card hsub
  | succ D ih =>
      let A := univ.filter fun S : Finset T ↦ #S ≤ D
      have hsub : (univ.filter fun S : Finset T ↦ #S ≤ D + 1) ⊆
          A ∪ (univ ×ˢ A).image (fun p : T × Finset T ↦ insert p.1 p.2) := fun S hS ↦ by
        simp only [mem_filter, mem_univ, true_and] at hS
        by_cases hle : #S ≤ D
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hle⟩)
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #S)
          have he : #(S.erase a) ≤ D := by have := card_erase_of_mem ha; omega
          exact mem_union_right _ (mem_image.mpr
            ⟨(a, S.erase a), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩,
              insert_erase ha⟩)
      calc #(univ.filter fun S : Finset T ↦ #S ≤ D + 1)
          ≤ #A + #(univ ×ˢ A) := (card_le_card hsub).trans
              ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
        _ = (Fintype.card T + 1) * #A := by rw [card_product, card_univ]; ring
        _ ≤ (Fintype.card T + 1) ^ (D + 1) := by
            rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private lemma natDegree_modAmpBase_le (k : ℕ) : (modAmpBase k).natDegree ≤ 2 * k - 1 := by
  rcases k with _ | k
  · simp [modAmpBase_zero]
  · rw [natDegree_modAmpBase (Nat.succ_pos k)]
private lemma modAmpBase_eval_pow_pred_modEq {p : ℕ} (hp : p.Prime) (k : ℕ) (z : ℤ) :
    (modAmpBase k).eval (z ^ (p - 1)) ≡
      (if z % (p : ℤ) ≠ 0 then 1 else 0) [ZMOD (p : ℤ) ^ k] := by
  by_cases h0 : z % (p : ℤ) = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
    have hdvd : (p : ℤ) ∣ z := Int.dvd_iff_emod_eq_zero.mpr h0
    have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact modAmpBase_eval_modEq_zero k (Int.modEq_zero_iff_dvd.mpr (dvd_pow hdvd (by omega)))
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    have hne : (z : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]; exact h0
    have hfermat : ((z ^ (p - 1) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
      simpa using ZMod.pow_card_sub_one_eq_one hne
    exact modAmpBase_eval_modEq_one k ((ZMod.intCast_eq_intCast_iff _ _ p).mp hfermat)
private lemma card_filter_sum_pow_eq_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty) :
    #(univ.filter fun r : F ↦ ∑ i ∈ S, r ^ (i : ℕ) = 0) ≤ N - 1 := by
  classical
  let P : Polynomial F := ∑ i ∈ S, Polynomial.X ^ (i : ℕ)
  obtain ⟨i₀, hi₀⟩ := hS
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc : (Polynomial.lcoeff F (i₀ : ℕ)) P = 0 := by simp [h0]
    rw [map_sum] at hc
    have h1 : ∑ i ∈ S, (Polynomial.lcoeff F (i₀ : ℕ)) (Polynomial.X ^ (i : ℕ)) = 1 := by
      rw [Finset.sum_eq_single i₀
        (fun _ _ hne ↦ by simp [Polynomial.coeff_X_pow, Fin.val_ne_of_ne hne.symm])
        (fun hnot ↦ absurd hi₀ hnot)]; simp
    exact one_ne_zero (h1.symm.trans hc)
  have hdeg : P.natDegree ≤ N - 1 :=
    (Polynomial.natDegree_sum_le S fun i ↦ (Polynomial.X : Polynomial F) ^ (i : ℕ)).trans
      (Finset.sup_le fun i _ ↦ by
        simp only [Function.comp_apply, Polynomial.natDegree_X_pow]; omega)
  have hsub : (univ.filter fun r : F ↦ ∑ i ∈ S, r ^ (i : ℕ) = 0).val ⊆ P.roots := fun r hr ↦ by
    rw [Finset.mem_val, Finset.mem_filter] at hr
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact (show Polynomial.eval r P = ∑ i ∈ S, r ^ (i : ℕ) from by
      change (Polynomial.evalRingHom r) (∑ i ∈ S, Polynomial.X ^ (i : ℕ)) = _; simp [map_sum]).trans
      hr.2
  have hcard : #(univ.filter fun r : F ↦ ∑ i ∈ S, r ^ (i : ℕ) = 0) ≤ P.roots.card := by
    simpa [Finset.card_def] using
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  exact hcard.trans ((Polynomial.card_roots' P).trans hdeg)
private noncomputable def orTest {F κ ι : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype κ]
    (b : Module.Basis κ (ZMod 2) F) (e : ι → F) (A : Finset ι) (y : ι → Bool) : ℤ :=
  1 - ∏ j, (1 - ∑ w ∈ A, ((b.repr (e w) j).val : ℤ) * bitVal ℤ (y w))
private lemma orTest_congr {F κ ι : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype κ]
    (b : Module.Basis κ (ZMod 2) F) (e : ι → F) (A : Finset ι) {y y' : ι → Bool}
    (h : ∀ w ∈ A, y w = y' w) : orTest b e A y = orTest b e A y' := by
  simp only [orTest]; congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.sum_congr rfl fun w hw ↦ by rw [h w hw]]
private lemma orTest_emod_two_ne_zero_iff {F κ ι : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    [Fintype κ] (b : Module.Basis κ (ZMod 2) F) (e : ι → F) (A : Finset ι) (y : ι → Bool) :
    orTest b e A y % 2 ≠ 0 ↔ ∑ w ∈ A with y w = true, e w ≠ 0 := by
  classical
  set P := ∑ w ∈ A with y w = true, e w
  have hcoord : ∀ j, ((∑ w ∈ A, ((b.repr (e w) j).val : ℤ) * bitVal ℤ (y w) : ℤ) : ZMod 2) =
      b.repr P j := fun j ↦ by
    rw [map_sum, sum_apply, Finset.sum_filter, Int.cast_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by cases y w <;> simp [bitVal]
  have hcast : ((orTest b e A y : ℤ) : ZMod 2) = 1 - ∏ j, (1 - b.repr P j) := by
    simp only [orTest, Int.cast_sub, Int.cast_one, Int.cast_prod, hcoord]
  have hmod : orTest b e A y % 2 ≠ 0 ↔ ((orTest b e A y : ℤ) : ZMod 2) ≠ 0 := by
    rw [Ne, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]; norm_cast
  rw [hmod, hcast, Ne, sub_eq_zero, eq_comm]
  have hprod : ∏ j, (1 - b.repr P j) = 1 ↔ b.repr P = 0 := ⟨fun h ↦ by
    ext j; refine (ZMod2_eq_zero_or_one (b.repr P j)).resolve_right fun hj ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr hj.symm)] at h
    exact absurd h (by decide), fun h ↦ by simp [h]⟩
  rw [hprod, LinearEquiv.map_eq_zero_iff]
private lemma orTest_mem_lowDegree {F κ ι T : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    [Fintype κ] (b : Module.Basis κ (ZMod 2) F) (e : ι → F) (A : Finset ι)
    {g : ι → (T → Bool) → Bool}
    (hg : ∀ w ∈ A, (fun v ↦ bitVal ℤ (g w v)) ∈ lowDegree ℤ T 1) :
    (fun v ↦ orTest b e A fun w ↦ g w v) ∈ lowDegree ℤ T (Fintype.card κ) := by
  have h : (fun v ↦ orTest b e A fun w ↦ g w v) =
      1 - ∏ j, (1 - ∑ w ∈ A, ((b.repr (e w) j).val : ℤ) • fun v ↦ bitVal ℤ (g w v)) :=
    funext fun _ ↦ by
      simp only [orTest, Pi.sub_apply, Pi.one_apply, Finset.prod_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
  rw [h]; refine one_sub_mem_lowDegree ?_
  simpa using prod_mem_lowDegree (Finset.univ : Finset κ) (a := 1)
    (f := fun j ↦ 1 - ∑ w ∈ A, ((b.repr (e w) j).val : ℤ) • fun v ↦ bitVal ℤ (g w v))
    fun _ _ ↦ one_sub_mem_lowDegree
      (sum_mem_lowDegree _ fun w hw ↦ Submodule.smul_mem _ _ (hg w hw))
private abbrev BinaryField (κ : ℕ) : Type := @GaloisField 2 ⟨Nat.prime_two⟩ κ
@[instance_reducible]
private noncomputable def binaryFieldFintype (κ : ℕ) : Fintype (BinaryField κ) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; Fintype.ofFinite (GaloisField 2 κ)
private lemma binaryField_card {κ : ℕ} (hκ : κ ≠ 0) :
    @Fintype.card (BinaryField κ) (binaryFieldFintype κ) = 2 ^ κ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (BinaryField κ) := binaryFieldFintype κ
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 κ hκ
private noncomputable def binaryFieldBasis {κ : ℕ} (hκ : κ ≠ 0) :
    Module.Basis (Fin κ) (ZMod 2) (BinaryField κ) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (Module.finBasis (ZMod 2) (GaloisField 2 κ)).reindex (finCongr (GaloisField.finrank 2 hκ))

/-! ### Conjunction and Majority Boolean functions -/

/-- The `n`-bit conjunction Boolean function `AND_n`: `true` iff all `n` input bits are `true`. -/
@[expose]
def andBool (n : ℕ) : BooleanFunction n :=
  ofWeightProfile fun w : Fin (n + 1) ↦ decide (n ≤ (w : ℕ))

/-- `andBool n x` is `true` iff every bit of `x` is `true`. -/
theorem andBool_eq_true_iff {n : ℕ} {x : BitString n} :
    andBool n x = true ↔ ∀ i : Fin n, x i = true := by
  simp only [andBool, ofWeightProfile, decide_eq_true_eq]
  rw [weight]
  constructor
  · intro h i
    have hle : #(univ : Finset (Fin n)) ≤ #(univ.filter fun j : Fin n ↦ x j = true) := by
      simpa using h
    have heq := Finset.eq_of_subset_of_card_le (subset_univ _) hle
    have hi : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := heq.symm ▸ mem_univ i
    exact (mem_filter.mp hi).2
  · intro h
    have heq : (univ.filter fun j : Fin n ↦ x j = true) = univ := by ext i; simp [h i]
    simp [heq]

/-- `andBool n` is symmetric. -/
theorem isSymmetric_andBool (n : ℕ) : (andBool n).IsSymmetric :=
  isSymmetric_ofWeightProfile _

/-- The `n`-bit majority Boolean function `MAJ_n`: `true` iff at least `⌈n / 2⌉ = (n + 1) / 2`
input bits are `true`. -/
@[expose]
def majorityBool (n : ℕ) : BooleanFunction n :=
  ofWeightProfile fun w : Fin (n + 1) ↦ decide ((n + 1) / 2 ≤ (w : ℕ))

/-- `majorityBool n` is symmetric. -/
theorem isSymmetric_majorityBool (n : ℕ) : (majorityBool n).IsSymmetric :=
  isSymmetric_ofWeightProfile _

/-- **Seeded `𝔽₂` probabilistic polynomial upper bound for the torus degree of `AND_n`**
(Razborov 1987; Bhrushundi–Hosseini–Lovett–Rao 2019, Lemma 14). For every `n, κ : ℕ` with
`1 ≤ κ` and `(n - 1 : ℝ) ≤ ε * 2 ^ (κ + 1)`, we have
`torusDegree ε (andBool n) ≤ (2 * κ + 1) * κ`. -/
theorem torusDegree_andBool_le_of_pow {n κ : ℕ} (hκ : 1 ≤ κ) {ε : ℝ}
    (hε : ((n - 1 : ℕ) : ℝ) ≤ ε * (2 : ℝ) ^ (κ + 1)) :
    torusDegree ε (andBool n) ≤ (2 * κ + 1) * κ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := BinaryField κ
  let _ : Fintype F := binaryFieldFintype κ
  have hcard : Fintype.card F = 2 ^ κ := binaryField_card (by omega)
  let b : Module.Basis (Fin κ) (ZMod 2) F := binaryFieldBasis (by omega)
  let qr : F → BitString n → ℤ := fun r x ↦
    orTest b (fun i : Fin n ↦ r ^ (i : ℕ)) univ (fun i ↦ !x i)
  let hr : F → BitString n → ℤ := fun r x ↦ (modAmpBase (κ + 1)).eval (qr r x)
  have hqr_deg : ∀ r : F, qr r ∈ lowDegree ℤ (Fin n) κ := fun r ↦ by
    simpa using orTest_mem_lowDegree b (fun i : Fin n ↦ r ^ (i : ℕ)) univ
      (g := fun i (x : BitString n) ↦ !x i)
      (fun i _ ↦ comp_not_mem_lowDegree (bitVal_mem_lowDegree i))
  have hhr_deg : ∀ r : F, hr r ∈ lowDegree ℤ (Fin n) ((2 * κ + 1) * κ) := fun r ↦
    polynomial_eval_mem_lowDegree (hqr_deg r) (by have := natDegree_modAmpBase_le (κ + 1); omega)
  let p : BitString n → ℝ := fun x ↦
    (1 / 2 : ℝ) - ((2 : ℝ) ^ (κ + 1))⁻¹ * ∑ r : F, (hr r x : ℝ)
  have hp_deg : p ∈ lowDegree ℝ (Fin n) ((2 * κ + 1) * κ) := by
    refine Submodule.sub_mem _ (const_mem_lowDegree _ (1 / 2)) (Submodule.smul_mem _ _ ?_)
    have hsum_mem : (∑ r : F, fun x : BitString n ↦ (hr r x : ℝ)) ∈
        lowDegree ℝ (Fin n) ((2 * κ + 1) * κ) :=
      sum_mem_lowDegree univ fun r _ ↦ intCast_mem_lowDegree (hhr_deg r)
    convert hsum_mem using 1; funext x; simp [Finset.sum_apply]
  refine torusDegree_le_of_mem_lowDegree hp_deg fun x ↦ ?_
  let bit : F → ℤ := fun r ↦ if qr r x % 2 = 0 then 0 else 1
  have hmod : ∀ r : F, ∃ m : ℤ, hr r x = bit r + (2 : ℤ) ^ (κ + 1) * m := fun r ↦ by
    refine Int.modEq_iff_add_fac.mp (Int.ModEq.symm ?_)
    by_cases h0 : qr r x % 2 = 0
    · simp only [bit, h0, ↓reduceIte, hr]
      exact modAmpBase_eval_modEq_zero (κ + 1)
        (Int.modEq_zero_iff_dvd.mpr (Int.dvd_iff_emod_eq_zero.mpr h0))
    · simp only [bit, h0, ↓reduceIte, hr]
      have h1' : qr r x % 2 = 1 := by omega
      exact modAmpBase_eval_modEq_one (κ + 1) (by rw [Int.ModEq, h1']; norm_num)
  choose m hm using hmod
  refine ⟨-(∑ r : F, m r), ?_⟩
  have hpow_ne : ((2 : ℝ) ^ (κ + 1)) ≠ 0 := by positivity
  have hsimp : p x - bitVal ℝ (andBool n x) / 2 - ((-(∑ r : F, m r) : ℤ) : ℝ) =
      (1 / 2 - bitVal ℝ (andBool n x) / 2) - ((2 : ℝ) ^ (κ + 1))⁻¹ * ∑ r : F, (bit r : ℝ) := by
    have hsum : ∑ r : F, (hr r x : ℝ) =
        (∑ r : F, (bit r : ℝ)) + (2 : ℝ) ^ (κ + 1) * ∑ r : F, (m r : ℝ) := by
      simp only [hm, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [p, hsum, mul_add, inv_mul_cancel_left₀ hpow_ne, Int.cast_neg, Int.cast_sum]; ring
  rw [hsimp]
  have hbit_iff : ∀ r : F, qr r x % 2 ≠ 0 ↔
      ∑ i ∈ univ.filter (fun i : Fin n ↦ x i = false), r ^ (i : ℕ) ≠ 0 := fun r ↦ by
    simpa [qr] using orTest_emod_two_ne_zero_iff b (fun i : Fin n ↦ r ^ (i : ℕ)) univ (fun i ↦ !x i)
  by_cases hand : andBool n x = true
  · have hfilt : (univ.filter fun i : Fin n ↦ x i = false) = ∅ :=
      filter_eq_empty_iff.mpr fun i _ ↦ by simp [andBool_eq_true_iff.mp hand i]
    have hsum0 : ∑ r : F, (bit r : ℝ) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      have h0 : qr r x % 2 = 0 := by
        by_contra hne; have := (hbit_iff r).mp hne; simp [hfilt] at this
      simp [bit, h0]
    simpa [hand, bitVal, hsum0] using nonneg_of_mul_nonneg_left
      ((Nat.cast_nonneg _).trans hε) (by positivity : (0 : ℝ) < 2 ^ (κ + 1))
  · have hfalse : andBool n x = false := Bool.eq_false_iff.mpr hand
    have hne : (univ.filter fun i : Fin n ↦ x i = false).Nonempty := by
      rw [filter_nonempty_iff]; by_contra hno; push Not at hno
      exact hand (andBool_eq_true_iff.mpr fun i ↦
        Bool.eq_true_of_not_eq_false (hno i (mem_univ i)))
    let bad : Finset F := univ.filter fun r : F ↦
      ∑ i ∈ univ.filter (fun i : Fin n ↦ x i = false), r ^ (i : ℕ) = 0
    have hbad : #bad ≤ n - 1 := card_filter_sum_pow_eq_zero_le (F := F) hne
    have hgood_sum : ∑ r : F, (bit r : ℝ) = ((Fintype.card F - #bad : ℕ) : ℝ) := by
      have h1 : ∑ r : F, (bit r : ℝ) = (#(univ.filter fun r : F ↦ r ∉ bad) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ bad
        · have h0 : qr r x % 2 = 0 := by
            by_contra h'; exact (hbit_iff r).mp h' (mem_filter.mp hr).2
          simp [bit, hr, h0]
        · have hne' : qr r x % 2 ≠ 0 :=
            (hbit_iff r).mpr fun hs ↦ hr (mem_filter.mpr ⟨mem_univ r, hs⟩)
          simp [bit, hr, show qr r x % 2 = 1 by omega]
      rw [h1]; congr 2
      rw [show (univ.filter fun r : F ↦ r ∉ bad) = badᶜ by ext; simp, card_compl]
    have hval : (1 / 2 : ℝ) - ((2 : ℝ) ^ (κ + 1))⁻¹ * ((Fintype.card F - #bad : ℕ) : ℝ) =
        (#bad : ℝ) / (2 : ℝ) ^ (κ + 1) := by
      rw [Nat.cast_sub (card_le_univ bad), hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp; ring
    rw [hfalse, bitVal, hgood_sum]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero, hval]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hbad).trans hε

/-- **Asymmetric torus degree upper bound for `AND_n`**: for every `n ≥ 1` and every
`0 < ε < 1 / 4`, `torusDegree ε (andBool n) ≤ 10 * (Real.logb 2 (n / ε)) ^ 2`. -/
theorem torusDegree_andBool_le_logb_sq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (torusDegree ε (andBool n) : ℝ) ≤ 10 * (Real.logb 2 ((n : ℝ) / ε)) ^ 2 := by
  have hratio_gt : (4 : ℝ) < (n : ℝ) / ε := by
    rw [lt_div_iff₀ hε0]; have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_gt : (2 : ℝ) < Real.logb 2 ((n : ℝ) / ε) := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hratio_gt
    linarith
  let κ : ℕ := ⌊Real.logb 2 ((n : ℝ) / ε)⌋₊ + 1
  have hpow : (n : ℝ) / ε ≤ (2 : ℝ) ^ κ := by
    have hlt : Real.logb 2 ((n : ℝ) / ε) < (κ : ℝ) := by
      simpa [κ] using Nat.lt_floor_add_one (Real.logb 2 ((n : ℝ) / ε))
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by positivity : 0 < (n : ℝ) / ε), ← Real.rpow_natCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).le
  have hcond : ((n - 1 : ℕ) : ℝ) ≤ ε * (2 : ℝ) ^ (κ + 1) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ κ * ε := (div_le_iff₀ hε0).mp hpow
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hpos : 0 < (2 : ℝ) ^ κ * ε := by positivity
    have heq : ε * (2 : ℝ) ^ (κ + 1) = 2 * ((2 : ℝ) ^ κ * ε) := by rw [pow_succ]; ring
    linarith
  have hdeg := torusDegree_andBool_le_of_pow (Nat.succ_pos _) hcond
  have hκ_le : (κ : ℝ) ≤ (3 / 2 : ℝ) * Real.logb 2 ((n : ℝ) / ε) := by
    have hfl := Nat.floor_le (show 0 ≤ Real.logb 2 ((n : ℝ) / ε) by linarith)
    simp only [κ, Nat.cast_add, Nat.cast_one]; linarith
  calc (torusDegree ε (andBool n) : ℝ) ≤ (((2 * κ + 1) * κ : ℕ) : ℝ) := Nat.cast_le.mpr hdeg
    _ = (2 * (κ : ℝ) + 1) * (κ : ℝ) := by push_cast; ring
    _ ≤ 10 * (Real.logb 2 ((n : ℝ) / ε)) ^ 2 := by nlinarith

/-! ### Private `SYM ∘ AND` and modular polynomial layer collapse -/

private structure ModPolyLayer (T : Type*) where
  p : ℕ
  q : T → (T → Bool) → ℤ
private def ModPolyLayer.step {T : Type*} (L : ModPolyLayer T) (v : T → Bool) : T → Bool :=
  fun t ↦ decide (L.q t v % L.p ≠ 0)
private lemma ModPolyLayer.step_eq_true_iff {T : Type*} (L : ModPolyLayer T) (v : T → Bool)
    (t : T) : L.step v t = true ↔ L.q t v % (L.p : ℤ) ≠ 0 := by simp [ModPolyLayer.step]
private def ModPolyLayer.run {T : Type*} (Ls : List (ModPolyLayer T)) (v : T → Bool) : T → Bool :=
  Ls.foldr ModPolyLayer.step v
private lemma ModPolyLayer.run_cons {T : Type*} (L : ModPolyLayer T) (Ls : List (ModPolyLayer T))
    (v : T → Bool) : ModPolyLayer.run (L :: Ls) v = L.step (ModPolyLayer.run Ls v) := rfl
private lemma ModPolyLayer.run_append {T : Type*} (Ls Ls' : List (ModPolyLayer T)) (v : T → Bool) :
    ModPolyLayer.run (Ls ++ Ls') v = ModPolyLayer.run Ls (ModPolyLayer.run Ls' v) := by
  simp only [ModPolyLayer.run, List.foldr_append]
private def gatesCount {T : Type*} (G : Multiset (Finset T)) (v : T → Bool) : ℕ :=
  G.countP fun S ↦ ∀ t ∈ S, v t = true
private lemma natCast_gatesCount_eq_sum {T : Type*} (G : Multiset (Finset T)) (v : T → Bool) :
    (gatesCount G v : ℤ) = (G.map fun S ↦ monomial ℤ S v).sum := by
  induction G using Multiset.induction_on with
  | empty => simp [gatesCount]
  | cons S G ih =>
      simp only [gatesCount, Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons,
        monomial_apply] at ih ⊢; split_ifs <;> push_cast <;> omega
private lemma sum_prod_mem_lowDegree {T : Type*} {G : Multiset (Finset T)} {F E : ℕ}
    (hG : ∀ S ∈ G, #S ≤ F) {g : T → (T → Bool) → ℤ} (hg : ∀ t, g t ∈ lowDegree ℤ T E) :
    (fun v ↦ (G.map fun S ↦ ∏ t ∈ S, g t v).sum) ∈ lowDegree ℤ T (F * E) := by
  induction G using Multiset.induction_on with
  | empty => exact Submodule.zero_mem _
  | cons S G ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine Submodule.add_mem _ (lowDegree_mono
        (Nat.mul_le_mul_right E (hG S (Multiset.mem_cons_self S G))) ?_)
        (ih fun S' hS' ↦ hG S' (Multiset.mem_cons_of_mem hS'))
      simpa only [Finset.prod_fn] using prod_mem_lowDegree S fun t _ ↦ hg t
private noncomputable def amplifiedCount {T : Type*} (G : Multiset (Finset T))
    (L : ModPolyLayer T) (k : ℕ) (v : T → Bool) : ℤ :=
  (G.map fun S ↦ ∏ t ∈ S, (modAmpBase k).eval (L.q t v ^ (L.p - 1))).sum
private lemma amplifiedCount_mem_lowDegree {T : Type*} (G : Multiset (Finset T))
    (L : ModPolyLayer T) {F D : ℕ} (hF : ∀ S ∈ G, #S ≤ F)
    (hq : ∀ t, L.q t ∈ lowDegree ℤ T D) (k : ℕ) :
    amplifiedCount G L k ∈ lowDegree ℤ T (F * ((2 * k - 1) * ((L.p - 1) * D))) :=
  sum_prod_mem_lowDegree hF fun t ↦
    polynomial_eval_mem_lowDegree (pow_mem_lowDegree (hq t) _) (natDegree_modAmpBase_le k)
private lemma amplifiedCount_modEq {T : Type*} (G : Multiset (Finset T)) (L : ModPolyLayer T)
    (hp : L.p.Prime) (k : ℕ) (v : T → Bool) :
    amplifiedCount G L k v ≡ (gatesCount G (L.step v) : ℤ) [ZMOD ((L.p ^ k : ℕ) : ℤ)] := by
  rw [natCast_gatesCount_eq_sum, ← ZMod.intCast_eq_intCast_iff]
  simp only [amplifiedCount, Int.cast_multiset_sum, Multiset.map_map, Function.comp_def,
    Int.cast_prod, monomial]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun S _ ↦ Finset.prod_congr rfl fun t _ ↦
    (ZMod.intCast_eq_intCast_iff _ _ _).2 ?_)
  simpa only [ModPolyLayer.step, bitVal, decide_eq_true_eq, Nat.cast_pow] using
    modAmpBase_eval_pow_pred_modEq hp k (L.q t v)

private lemma exists_gates_modEq_of_mem_lowDegree {T : Type*} [Fintype T] {D M : ℕ}
    {c : (T → Bool) → ℤ} (hc : c ∈ lowDegree ℤ T D) (hM : 0 < M) :
    ∃ G : Multiset (Finset T), (∀ S ∈ G, #S ≤ D) ∧
      Multiset.card G ≤ M * (Fintype.card T + 1) ^ D ∧
      ∀ v, (gatesCount G v : ℤ) ≡ c v [ZMOD (M : ℤ)] := by
  classical
  obtain ⟨μ, hμ⟩ := exists_coeffs_of_mem_lowDegree hc
  let filt := univ.filter fun S : Finset T ↦ #S ≤ D
  refine ⟨filt.val.bind fun S ↦ Multiset.replicate (μ S % M).toNat S, fun S hS ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨_, hU, hSU⟩ := Multiset.mem_bind.mp hS
    exact Multiset.eq_of_mem_replicate hSU ▸ (mem_filter.mp hU).2
  · rw [Multiset.card_bind]
    change ∑ S ∈ filt, Multiset.card (Multiset.replicate _ S) ≤ _
    simp only [Multiset.card_replicate]
    exact ((sum_le_sum fun _ _ ↦ Int.toNat_le.mpr
      (Int.emod_lt_of_pos _ (by exact_mod_cast hM)).le).trans_eq
      (by rw [sum_const, smul_eq_mul, mul_comm])).trans
      (Nat.mul_le_mul_left M (card_filter_card_le_le_pow D))
  · rw [natCast_gatesCount_eq_sum, hμ v]
    simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul]
    change ∑ S ∈ filt, ((μ S % (M : ℤ)).toNat : ℤ) * monomial ℤ S v ≡ _ [ZMOD (M : ℤ)]
    refine Int.ModEq.sum fun S _ ↦ Int.ModEq.mul_right _ ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))]; exact Int.mod_modEq _ _

private lemma torus_collapse_step {T : Type*} [Fintype T]
    (G : Multiset (Finset T)) (L : ModPolyLayer T) {B F S : ℕ} (_hB : 2 ≤ B)
    (hp : L.p.Prime) (hpB : L.p ≤ B) (hq : ∀ t, L.q t ∈ lowDegree ℤ T B)
    (hT : Fintype.card T + 1 ≤ 2 ^ B) (hF : ∀ U ∈ G, #U ≤ F) (hS : Multiset.card G ≤ 2 ^ S)
    (α : ℝ) (e : ℕ) :
    ∃ (G' : Multiset (Finset T)) (α' : ℝ),
      (∀ U ∈ G', #U ≤ 2 * (S + e + 1) * B ^ 2 * F) ∧
      Multiset.card G' ≤ 2 ^ (B * (S + e + 1 + 2 * (S + e + 1) * B ^ 2 * F)) ∧
      ∀ w : T → Bool, ∃ z : ℤ,
        |α' * (gatesCount G' w : ℝ) - α * (gatesCount G (L.step w) : ℝ) - (z : ℝ)| ≤
          ((2 : ℝ) ^ (e + 1))⁻¹ := by
  classical
  let k : ℕ := S + e + 1; let M : ℕ := L.p ^ k
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  let D' : ℕ := F * ((2 * k - 1) * ((L.p - 1) * B))
  have hD'_le : D' ≤ 2 * (S + e + 1) * B ^ 2 * F :=
    (Nat.mul_le_mul_left F (Nat.mul_le_mul (Nat.sub_le _ _)
      (Nat.mul_le_mul_right B ((Nat.sub_le _ _).trans hpB)))).trans_eq (by simp [k]; ring)
  obtain ⟨G', hG'_fan, hG'_card, hG'_mod⟩ :=
    exists_gates_modEq_of_mem_lowDegree (amplifiedCount_mem_lowDegree G L hF hq k) hM_pos
  let q_int : ℤ := round (α * (M : ℝ)); let α' : ℝ := (q_int : ℝ) / (M : ℝ)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hG'_size : Multiset.card G' ≤ 2 ^ (B * (S + e + 1 + 2 * (S + e + 1) * B ^ 2 * F)) := by
    have hMp : M ≤ 2 ^ (B * k) :=
      (Nat.pow_le_pow_left (hpB.trans Nat.lt_two_pow_self.le) k).trans_eq (pow_mul 2 B k).symm
    exact (hG'_card.trans (Nat.mul_le_mul hMp ((Nat.pow_le_pow_left hT D').trans
      (Nat.pow_le_pow_right (by norm_num) hD'_le)))).trans_eq
      (by rw [← pow_mul, ← pow_add]; congr 1; simp [k]; ring)
  refine ⟨G', α', fun U hU ↦ (hG'_fan U hU).trans hD'_le, hG'_size, fun w ↦ ?_⟩
  obtain ⟨u, hu⟩ := Int.modEq_iff_add_fac.mp
    ((hG'_mod w).trans (amplifiedCount_modEq G L hp k w)).symm
  refine ⟨q_int * u, ?_⟩
  have hu_real : (gatesCount G' w : ℝ) = (gatesCount G (L.step w) : ℝ) + (M : ℝ) * (u : ℝ) := by
    exact_mod_cast hu
  have hdiff : α' * (gatesCount G' w : ℝ) - α * (gatesCount G (L.step w) : ℝ) -
      ((q_int * u : ℤ) : ℝ) =
      ((q_int : ℝ) - α * (M : ℝ)) / (M : ℝ) * (gatesCount G (L.step w) : ℝ) := by
    simp only [α', hu_real, Int.cast_mul]; field_simp; ring
  have hcnt_nn : (0 : ℝ) ≤ (gatesCount G (L.step w) : ℝ) := Nat.cast_nonneg _
  rw [hdiff, abs_mul, abs_div, abs_of_pos hM_real, abs_of_nonneg hcnt_nn]
  have hround : |(q_int : ℝ) - α * (M : ℝ)| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have hcnt : (gatesCount G (L.step w) : ℝ) ≤ (2 : ℝ) ^ S := by
    exact_mod_cast (@Multiset.countP_le_card _ _ (fun _ ↦ Finset.decidableDforallFinset) G).trans hS
  have hM_ge : (2 : ℝ) ^ S * (2 : ℝ) ^ (e + 1) ≤ (M : ℝ) := by
    exact_mod_cast (show 2 ^ S * 2 ^ (e + 1) ≤ M by
      rw [← pow_add]; exact Nat.pow_le_pow_left hp.two_le k)
  calc |(q_int : ℝ) - α * (M : ℝ)| / (M : ℝ) * (gatesCount G (L.step w) : ℝ)
      ≤ (1 / 2) / (M : ℝ) * (2 : ℝ) ^ S := by gcongr
    _ ≤ (1 / 2) * ((2 : ℝ) ^ (e + 1))⁻¹ := by
        rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr
        rw [div_le_iff₀ hM_real, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hM_ge
    _ ≤ ((2 : ℝ) ^ (e + 1))⁻¹ := by
        have : (0 : ℝ) ≤ ((2 : ℝ) ^ (e + 1))⁻¹ := by positivity
        linarith

/-- Recursive polylogarithmic envelope `(4 * B) ^ (5 ^ t)` across a tower of `t` layers. -/
private lemma torus_collapse_run {T : Type*} [Fintype T]
    (G : Multiset (Finset T)) (Ls : List (ModPolyLayer T)) (B : ℕ) (hB : 2 ≤ B)
    (hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ T B)
    (hT : Fintype.card T + 1 ≤ 2 ^ B)
    (hF : ∀ U ∈ G, #U ≤ B) (hS : Multiset.card G ≤ 2 ^ B)
    (α : ℝ) (e : ℕ) (he : e + Ls.length ≤ B) :
    ∃ p ∈ lowDegree ℝ T ((4 * B) ^ (5 ^ Ls.length)),
      ∀ v : T → Bool, ∃ z : ℤ,
        |p v - α * (gatesCount G (ModPolyLayer.run Ls v) : ℝ) - (z : ℝ)| ≤
          ((2 : ℝ) ^ e)⁻¹ := by
  classical
  suffices hgen : ∀ (Ls : List (ModPolyLayer T)) (G : Multiset (Finset T)) (K : ℕ) (α : ℝ)
      (e : ℕ), B ≤ K →
      (∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ T B) →
      (∀ U ∈ G, #U ≤ K) → Multiset.card G ≤ 2 ^ K → e + Ls.length ≤ K →
      ∃ p ∈ lowDegree ℝ T ((4 * K) ^ (5 ^ Ls.length)),
        ∀ v : T → Bool, ∃ z : ℤ,
          |p v - α * (gatesCount G (ModPolyLayer.run Ls v) : ℝ) - (z : ℝ)| ≤ ((2 : ℝ) ^ e)⁻¹ from
    hgen Ls G B α e le_rfl hLs hF hS he
  intro Ls'
  induction Ls' with
  | nil =>
      intro G₀ K α₀ e₀ _ _ hF₀ _ _
      have hZ : (fun v : T → Bool ↦ (gatesCount G₀ v : ℤ)) ∈ lowDegree ℤ T K := by
        have heq : (fun v : T → Bool ↦ (gatesCount G₀ v : ℤ)) =
            fun v ↦ (G₀.map fun U ↦ ∏ t ∈ U, bitVal ℤ (v t)).sum :=
          funext fun v ↦ natCast_gatesCount_eq_sum G₀ v
        simpa [heq] using sum_prod_mem_lowDegree hF₀ (fun t ↦ bitVal_mem_lowDegree (R := ℤ) t)
      refine ⟨fun v ↦ α₀ * (gatesCount G₀ v : ℝ),
        lowDegree_mono (by simp; omega) (Submodule.smul_mem _ α₀ (intCast_mem_lowDegree hZ)),
        fun v ↦ ⟨0, by simp [ModPolyLayer.run]⟩⟩
  | cons L Ls'' ih =>
      intro G₀ K α₀ e₀ hBK hLs' hF₀ hS₀ he₀
      have hK2 : 2 ≤ K := hB.trans hBK
      obtain ⟨hp, hpB, hq⟩ := hLs' L List.mem_cons_self
      obtain ⟨G', α', hG'_fan, hG'_size, hstep⟩ :=
        torus_collapse_step G₀ L hB hp hpB hq hT hF₀ hS₀ α₀ e₀
      let K' : ℕ := 6 * K ^ 5
      have hke : K + e₀ + 1 ≤ 2 * K := by simp [List.length_cons] at he₀; omega
      have hfan_le : 2 * (K + e₀ + 1) * B ^ 2 * K ≤ 4 * K ^ 4 :=
        (Nat.mul_le_mul_right K (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hke)
          (Nat.pow_le_pow_left hBK 2))).trans_eq (by ring)
      have hK4_le : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hK2_le : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hK1_le : K ≤ K ^ 5 := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ K by omega) (show 1 ≤ 5 by norm_num)
      have hfan_K' : ∀ U ∈ G', #U ≤ K' := fun U hU ↦
        (hG'_fan U hU).trans (hfan_le.trans (by change 4 * K ^ 4 ≤ 6 * K ^ 5; omega))
      have hsize_K' : Multiset.card G' ≤ 2 ^ K' :=
        hG'_size.trans (Nat.pow_le_pow_right (by norm_num) <|
          calc B * (K + e₀ + 1 + 2 * (K + e₀ + 1) * B ^ 2 * K)
              ≤ K * (2 * K + 4 * K ^ 4) := Nat.mul_le_mul hBK (Nat.add_le_add hke hfan_le)
            _ = 2 * K ^ 2 + 4 * K ^ 5 := by ring
            _ ≤ 6 * K ^ 5 := by omega)
      have hBK' : B ≤ K' := hBK.trans (hK1_le.trans (by change K ^ 5 ≤ 6 * K ^ 5; omega))
      have heK' : (e₀ + 1) + Ls''.length ≤ K' :=
        (show (e₀ + 1) + Ls''.length = e₀ + (L :: Ls'').length by simp; omega) ▸
          he₀.trans (hK1_le.trans (by change K ^ 5 ≤ 6 * K ^ 5; omega))
      obtain ⟨p, hp_deg, hp_approx⟩ := ih G' K' α' (e₀ + 1) hBK'
        (fun L' hL' ↦ hLs' L' (List.mem_cons_of_mem L hL')) hfan_K' hsize_K' heK'
      have hdeg_le : (4 * K') ^ (5 ^ Ls''.length) ≤ (4 * K) ^ (5 ^ (L :: Ls'').length) := by
        have h4K' : 4 * K' ≤ (4 * K) ^ 5 :=
          (show 4 * K' = 24 * K ^ 5 by simp [K']; ring) ▸
            (Nat.mul_le_mul_right (K ^ 5) (by norm_num : 24 ≤ 1024)).trans_eq (by ring)
        exact ((Nat.pow_le_pow_left h4K' _).trans_eq (pow_mul _ _ _).symm).trans_eq
          (by congr 1; simp [List.length_cons, pow_succ, mul_comm])
      refine ⟨p, lowDegree_mono hdeg_le hp_deg, fun v ↦ ?_⟩
      obtain ⟨z₁, hz₁⟩ := hp_approx v
      obtain ⟨z₂, hz₂⟩ := hstep (ModPolyLayer.run Ls'' v)
      refine ⟨z₁ + z₂, ?_⟩
      simp only [ModPolyLayer.run_cons, Int.cast_add]
      calc |p v - α₀ * (gatesCount G₀ (L.step (ModPolyLayer.run Ls'' v)) : ℝ) -
            ((z₁ : ℝ) + (z₂ : ℝ))|
          = |(p v - α' * (gatesCount G' (ModPolyLayer.run Ls'' v) : ℝ) - (z₁ : ℝ)) +
              (α' * (gatesCount G' (ModPolyLayer.run Ls'' v) : ℝ) -
                α₀ * (gatesCount G₀ (L.step (ModPolyLayer.run Ls'' v)) : ℝ) - (z₂ : ℝ))| := by
            ring_nf
        _ ≤ ((2 : ℝ) ^ (e₀ + 1))⁻¹ + ((2 : ℝ) ^ (e₀ + 1))⁻¹ :=
            (abs_add_le _ _).trans (add_le_add hz₁ hz₂)
        _ = ((2 : ℝ) ^ e₀)⁻¹ := by rw [pow_succ]; field_simp; ring

/-! ### Prime-modulus polynomial tower for `BooleanCircuit.ModCircuit` -/

private abbrev CircuitSlot (n g m : ℕ) : Type :=
  (Fin n ⊕ Fin g) ⊕ (Fin g × Fin (m + 1) × Fin (m + 1))
private abbrev Seed (ℓ : ℕ) : Type := BinaryField (2 * ℓ + 2)
private def relDiv (m d : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  univ.filter fun pi ↦ (pi.1 : ℕ).Prime ∧ (pi.1 : ℕ) ^ ((pi.2 : ℕ) + 1) ∣ d
private lemma card_relDiv_le (m d : ℕ) : #(relDiv m d) ≤ (m + 1) ^ 2 :=
  (card_le_card (subset_univ _)).trans_eq (by simp [sq])
private def primesLe (m : ℕ) : List ℕ := (List.range (m + 1)).filter fun p ↦ decide p.Prime
private lemma mem_primesLe {m p : ℕ} : p ∈ primesLe m ↔ p < m + 1 ∧ p.Prime := by simp [primesLe]
private def widx {n g : ℕ} : Fin n ⊕ Fin g → ℕ | .inl i => i.val | .inr k => n + k.val
private lemma widx_injective {n g : ℕ} : Function.Injective (widx (n := n) (g := g))
  | .inl _, .inl _, h => congrArg Sum.inl (Fin.ext h)
  | .inl i, .inr k, h => absurd (h.symm.trans_lt i.isLt) (Nat.not_lt.mpr (Nat.le_add_right n k))
  | .inr k, .inl j, h => absurd (h.trans_lt j.isLt) (Nat.not_lt.mpr (Nat.le_add_right n k))
  | .inr _, .inr _, h => congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))
private lemma widx_lt {n g : ℕ} (a : Fin n ⊕ Fin g) : widx a < n + g := by
  cases a with
  | inl i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n g)
  | inr k => exact Nat.add_lt_add_left k.isLt n
private def wireEvalSlot {n g m k : ℕ} (hk : k ≤ g) (u : CircuitSlot n g m → Bool) :
    BooleanCircuit.Wire (Fin n) k → Bool
  | .const b => b | .input i => u (.inl (.inl i))
  | .gate j => u (.inl (.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩))
private def wireToIdx {n g k : ℕ} (hk : k ≤ g) :
    BooleanCircuit.Wire (Fin n) k → Option (Fin n ⊕ Fin g)
  | .const _ => none | .input i => some (.inl i)
  | .gate j => some (.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
private def nonConstWires {n g k : ℕ} (hk : k ≤ g)
    (s : Finset (BooleanCircuit.Wire (Fin n) k)) : Finset (Fin n ⊕ Fin g) :=
  s.biUnion fun w ↦ (wireToIdx hk w).toFinset
private lemma mem_nonConstWires {n g k : ℕ} (hk : k ≤ g)
    (s : Finset (BooleanCircuit.Wire (Fin n) k)) (a : Fin n ⊕ Fin g) :
    a ∈ nonConstWires hk s ↔ ∃ w ∈ s, wireToIdx hk w = some a := by
  simp [nonConstWires, Option.mem_toFinset]
private lemma wireEvalSlot_eq_of_wireToIdx {n g m k : ℕ} (hk : k ≤ g)
    (u : CircuitSlot n g m → Bool) {w : BooleanCircuit.Wire (Fin n) k} {a : Fin n ⊕ Fin g}
    (h : wireToIdx hk w = some a) : wireEvalSlot hk u w = u (.inl a) := by
  cases w with
  | const _ => simp [wireToIdx] at h
  | input _ => simp only [wireToIdx, Option.some.injEq] at h; subst h; rfl
  | gate _ => simp only [wireToIdx, Option.some.injEq] at h; subst h; rfl
private lemma bitVal_wireEvalSlot_mem_lowDegree {n g m k : ℕ} (hk : k ≤ g)
    (w : BooleanCircuit.Wire (Fin n) k) :
    (fun u : CircuitSlot n g m → Bool ↦ bitVal ℤ (wireEvalSlot hk u w)) ∈
      lowDegree ℤ (CircuitSlot n g m) 1 := by
  cases w with
  | const b => exact const_mem_lowDegree 1 (bitVal ℤ b)
  | input i => exact bitVal_mem_lowDegree (Sum.inl (Sum.inl i) : CircuitSlot n g m)
  | gate j =>
      exact bitVal_mem_lowDegree
        (Sum.inl (Sum.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) : CircuitSlot n g m)
private noncomputable def digitPoly {n g m k : ℕ} (hk : k ≤ g)
    (s : Finset (BooleanCircuit.Wire (Fin n) k)) (e : ℕ) (u : CircuitSlot n g m → Bool) : ℤ :=
  ∑ S ∈ s.powersetCard e, ∏ w ∈ S, bitVal ℤ (wireEvalSlot hk u w)
private lemma digitPoly_eq_choose {n g m k : ℕ} (hk : k ≤ g)
    (s : Finset (BooleanCircuit.Wire (Fin n) k)) (e : ℕ) (u : CircuitSlot n g m → Bool) :
    digitPoly hk s e u =
      (((s.filter fun w ↦ wireEvalSlot hk u w = true).card.choose e : ℕ) : ℤ) := by
  classical
  let T := s.filter fun w ↦ wireEvalSlot hk u w = true
  have hterm : ∀ S ∈ s.powersetCard e,
      (∏ w ∈ S, bitVal ℤ (wireEvalSlot hk u w)) = if S ∈ T.powersetCard e then 1 else 0 := by
    intro S hS; rw [mem_powersetCard] at hS
    by_cases hall : ∀ w ∈ S, wireEvalSlot hk u w = true
    · have hmem : S ∈ T.powersetCard e :=
        mem_powersetCard.mpr ⟨fun w hw ↦ mem_filter.mpr ⟨hS.1 hw, hall w hw⟩, hS.2⟩
      simp only [hmem, ↓reduceIte]; exact Finset.prod_eq_one fun w hw ↦ by simp [hall w hw, bitVal]
    · push Not at hall; obtain ⟨w, hwS, hwf⟩ := hall
      have hnot : S ∉ T.powersetCard e :=
        fun hmem ↦ hwf (mem_filter.mp ((mem_powersetCard.mp hmem).1 hwS)).2
      simp only [hnot, ↓reduceIte]
      exact Finset.prod_eq_zero hwS (by simp [Bool.eq_false_iff.mpr hwf, bitVal])
  calc digitPoly hk s e u
      = ∑ S ∈ s.powersetCard e, if S ∈ T.powersetCard e then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl hterm
    _ = ∑ _S ∈ T.powersetCard e, (1 : ℤ) := by
          rw [← Finset.sum_filter]; congr 1; ext S
          simp only [mem_filter, and_iff_right_iff_imp, mem_powersetCard]
          exact fun ⟨hST, hc⟩ ↦ ⟨hST.trans (filter_subset _ _), hc⟩
    _ = (((#T).choose e : ℕ) : ℤ) := by simp [Finset.card_powersetCard]
private lemma digitPoly_mem_lowDegree {n g m k : ℕ} (hk : k ≤ g)
    (s : Finset (BooleanCircuit.Wire (Fin n) k)) (e : ℕ) :
    digitPoly (m := m) hk s e ∈ lowDegree ℤ (CircuitSlot n g m) e := by
  have heq : digitPoly (m := m) hk s e =
      ∑ S ∈ s.powersetCard e, ∏ w ∈ S, fun u ↦ bitVal ℤ (wireEvalSlot hk u w) :=
    funext fun u ↦ by simp [digitPoly, Finset.sum_apply, Finset.prod_apply]
  rw [heq]; refine sum_mem_lowDegree _ fun S hS ↦ ?_
  simpa [(mem_powersetCard.mp hS).2] using prod_mem_lowDegree S (a := 1)
    (f := fun w u ↦ bitVal ℤ (wireEvalSlot hk u w)) fun w _ ↦ bitVal_wireEvalSlot_mem_lowDegree hk w
private noncomputable def gatePoly {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (r : Seed ℓ) (k : Fin C.size) (u : CircuitSlot n C.size m → Bool) : ℤ :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := binaryFieldBasis (κ := 2 * ℓ + 2) (by omega)
  let hk : k.val ≤ C.size := Nat.le_of_lt k.isLt
  match C.gates k with
  | .compl w => 1 - bitVal ℤ (wireEvalSlot hk u w)
  | .sup s =>
      if BooleanCircuit.Wire.const true ∈ s then 1
      else orTest b (fun a ↦ r ^ widx a) (nonConstWires hk s) fun a ↦ u (.inl a)
  | .inf s =>
      if BooleanCircuit.Wire.const false ∈ s then 0
      else 1 - orTest b (fun a ↦ r ^ widx a) (nonConstWires hk s) fun a ↦ !u (.inl a)
  | .modZero d _ _ _ => ∏ pi ∈ relDiv m d, (1 - bitVal ℤ (u (.inr (k, pi))))
private noncomputable def combineQ {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (r : Seed ℓ) : CircuitSlot n C.size m → (CircuitSlot n C.size m → Bool) → ℤ
  | .inl (.inl i) => fun u ↦ bitVal ℤ (u (.inl (.inl i)))
  | .inl (.inr k) => gatePoly C r k
  | .inr a => fun u ↦ bitVal ℤ (u (.inr a))
private noncomputable def digitQ {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (p₀ : ℕ) :
    CircuitSlot n C.size m → (CircuitSlot n C.size m → Bool) → ℤ
  | .inl a => fun u ↦ bitVal ℤ (u (.inl a))
  | .inr (k, pi) =>
      match C.gates k with
      | .modZero d _ _ s =>
          if (pi.1 : ℕ) = p₀ ∧ pi ∈ relDiv m d then
            digitPoly (Nat.le_of_lt k.isLt) s (p₀ ^ (pi.2 : ℕ))
          else fun u ↦ bitVal ℤ (u (.inr (k, pi)))
      | _ => fun u ↦ bitVal ℤ (u (.inr (k, pi)))
private structure SLayer (F S : Type*) where
  p : ℕ
  q : F → S → (S → Bool) → ℤ
private def SLayer.atSeed {F S : Type*} (L : SLayer F S) (r : F) : ModPolyLayer S := ⟨L.p, L.q r⟩
private def SLayer.lift {F S : Type*} (L : SLayer F S) : ModPolyLayer (F × S) :=
  ⟨L.p, fun t v ↦ L.q t.1 t.2 fun s ↦ v (t.1, s)⟩
private lemma SLayer.run_lift {F S : Type*} (Ls : List (SLayer F S)) (v : F × S → Bool)
    (r : F) (s : S) :
    ModPolyLayer.run (Ls.map SLayer.lift) v (r, s) =
      ModPolyLayer.run (Ls.map fun L ↦ L.atSeed r) (fun s' ↦ v (r, s')) s := by
  induction Ls generalizing s with
  | nil => rfl
  | cons L Ls ih =>
      simp only [List.map_cons, ModPolyLayer.run, List.foldr_cons, ModPolyLayer.step,
        SLayer.lift, SLayer.atSeed] at ih ⊢
      exact congrArg (fun b ↦ decide (L.q r s b % (L.p : ℤ) ≠ 0)) (funext fun s' ↦ ih s')
private lemma SLayer.lift_mem_lowDegree {F S : Type*} (L : SLayer F S) {D : ℕ}
    (h : ∀ r s, L.q r s ∈ lowDegree ℤ S D) (t : F × S) :
    L.lift.q t ∈ lowDegree ℤ (F × S) D :=
  comp_mem_lowDegree (ψ := fun v s ↦ v (t.1, s)) (fun s ↦ bitVal_mem_lowDegree (t.1, s)) (h t.1 t.2)
private noncomputable def macroS {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (ℓ : ℕ) :
    List (SLayer (Seed ℓ) (CircuitSlot n C.size m)) :=
  ⟨2, fun r ↦ combineQ C r⟩ :: (primesLe m).map fun p₀ ↦ ⟨p₀, fun _ ↦ digitQ C p₀⟩
private noncomputable def towerS {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (ℓ : ℕ) :
    ℕ → List (SLayer (Seed ℓ) (CircuitSlot n C.size m))
  | 0 => [] | d + 1 => macroS C ℓ ++ towerS C ℓ d
private lemma length_towerS {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (ℓ d : ℕ) :
    (towerS C ℓ d).length = d * ((primesLe m).length + 1) := by
  induction d with
  | zero => simp [towerS]
  | succ _ ih =>
      simp only [towerS, macroS, List.length_append, List.length_cons, List.length_map, ih]; ring
private lemma mem_macroS_of_mem_towerS {n m ℓ d : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    {L : SLayer (Seed ℓ) (CircuitSlot n C.size m)} (hL : L ∈ towerS C ℓ d) : L ∈ macroS C ℓ := by
  induction d with
  | zero => simp [towerS] at hL
  | succ _ ih => simp only [towerS, List.mem_append] at hL; exact hL.elim id ih
private lemma gatePoly_mem_lowDegree {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (r : Seed ℓ) (k : Fin C.size) :
    gatePoly C r k ∈ lowDegree ℤ (CircuitSlot n C.size m) (2 * ℓ + 2 + (m + 1) ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold gatePoly
  cases hg : C.gates k with
  | compl w =>
      dsimp only; exact lowDegree_mono (by omega)
        (one_sub_mem_lowDegree (bitVal_wireEvalSlot_mem_lowDegree (Nat.le_of_lt k.isLt) w))
  | sup s =>
      dsimp only; split_ifs
      · exact const_mem_lowDegree _ 1
      · exact lowDegree_mono (by simp only [Fintype.card_fin]; omega)
          (orTest_mem_lowDegree (binaryFieldBasis (κ := 2 * ℓ + 2) (by omega))
            (fun a ↦ r ^ widx a) (nonConstWires (Nat.le_of_lt k.isLt) s)
            (g := fun a (u : CircuitSlot n C.size m → Bool) ↦ u (.inl a))
            fun a _ ↦ bitVal_mem_lowDegree (Sum.inl a : CircuitSlot n C.size m))
  | inf s =>
      dsimp only; split_ifs
      · exact const_mem_lowDegree _ 0
      · exact lowDegree_mono (by simp only [Fintype.card_fin]; omega)
          (one_sub_mem_lowDegree (orTest_mem_lowDegree
            (binaryFieldBasis (κ := 2 * ℓ + 2) (by omega))
            (fun a ↦ r ^ widx a) (nonConstWires (Nat.le_of_lt k.isLt) s)
            (g := fun a (u : CircuitSlot n C.size m → Bool) ↦ !u (.inl a))
            fun a _ ↦ comp_not_mem_lowDegree
              (bitVal_mem_lowDegree (Sum.inl a : CircuitSlot n C.size m))))
  | modZero d _ _ _ =>
      dsimp only
      have h := prod_mem_lowDegree (relDiv m d) (a := 1)
        (f := fun pi (u : CircuitSlot n C.size m → Bool) ↦ 1 - bitVal ℤ (u (.inr (k, pi))))
        fun pi _ ↦ one_sub_mem_lowDegree
          (bitVal_mem_lowDegree (Sum.inr (k, pi) : CircuitSlot n C.size m))
      rw [Finset.prod_fn] at h
      exact lowDegree_mono (by have := card_relDiv_le m d; omega) h
private lemma layer_ok {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (hm : 0 < m)
    {L : SLayer (Seed ℓ) (CircuitSlot n C.size m)} (hL : L ∈ macroS C ℓ) :
    L.p.Prime ∧ L.p ≤ m + 2 ∧
      ∀ r s, L.q r s ∈ lowDegree ℤ (CircuitSlot n C.size m) (2 * ℓ + 2 + (m + 1) ^ 2) := by
  simp only [macroS, List.mem_cons, List.mem_map] at hL
  rcases hL with rfl | ⟨p₀, hp₀, rfl⟩
  · refine ⟨Nat.prime_two, show 2 ≤ m + 2 by omega, fun r s ↦ ?_⟩
    rcases s with (_ | k) | _
    · exact lowDegree_mono (by omega) (bitVal_mem_lowDegree _)
    · exact gatePoly_mem_lowDegree C r k
    · exact lowDegree_mono (by omega) (bitVal_mem_lowDegree _)
  · obtain ⟨hlt, hp⟩ := mem_primesLe.mp hp₀
    have hm2 : m ≤ 2 * ℓ + 2 + (m + 1) ^ 2 := by nlinarith
    refine ⟨hp, by simp only; omega, fun _ s ↦ lowDegree_mono hm2 ?_⟩
    rcases s with _ | ⟨k, pi⟩
    · exact lowDegree_mono (by omega) (bitVal_mem_lowDegree _)
    · simp only [digitQ]
      cases hg : C.gates k with
      | modZero d _ hdvd ws =>
          dsimp only; split_ifs with h
          · obtain ⟨rfl, hpi⟩ := h; have hmem := (mem_filter.mp hpi).2
            have hle : (pi.1 : ℕ) ^ (pi.2 : ℕ) ≤ m :=
              (Nat.pow_le_pow_right hmem.1.pos (Nat.le_succ _)).trans
                (Nat.le_of_dvd hm (hmem.2.trans hdvd))
            exact lowDegree_mono hle (digitPoly_mem_lowDegree (Nat.le_of_lt k.isLt) ws _)
          · exact lowDegree_mono (by omega) (bitVal_mem_lowDegree _)
      | compl _ | inf _ | sup _ =>
          dsimp only; exact lowDegree_mono (by omega) (bitVal_mem_lowDegree _)

/-! ### Correctness on good seeds and bad-seed count -/

private def traceVal {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (x : BitString n) :
    Fin n ⊕ Fin C.size → Bool | .inl i => x i | .inr k => C.gateVal x k
private def slotDepth {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) :
    Fin n ⊕ Fin C.size → ℕ | .inl _ => 0 | .inr k => C.gateDepth k
private def gateInputs {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (k : Fin C.size) :
    Finset (Fin n ⊕ Fin C.size) :=
  match C.gates k with
  | .sup s | .inf s => nonConstWires (Nat.le_of_lt k.isLt) s
  | .compl _ | .modZero _ _ _ _ => ∅
private def GoodAt {n g ℓ : ℕ} (r : Seed ℓ) (A : Finset (Fin n ⊕ Fin g))
    (y : Fin n ⊕ Fin g → Bool) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (∃ a ∈ A, y a = true) → ∑ a ∈ A with y a = true, r ^ widx a ≠ 0
private def Good {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m) (x : BitString n)
    (r : Seed ℓ) : Prop :=
  ∀ k : Fin C.size,
    GoodAt r (gateInputs C k) (traceVal C x) ∧ GoodAt r (gateInputs C k) (fun a ↦ !traceVal C x a)
open scoped Classical in
private lemma card_not_goodAt_le {n g ℓ : ℕ} (A : Finset (Fin n ⊕ Fin g))
    (y : Fin n ⊕ Fin g → Bool) :
    letI : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
    #{r : Seed ℓ | ¬GoodAt r A y} ≤ n + g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
  by_cases hA : (A.filter fun a ↦ y a = true).Nonempty
  · calc #{r : Seed ℓ | ¬GoodAt r A y}
        ≤ #{r : Seed ℓ | ∑ a ∈ A with y a = true, r ^ widx a = 0} := card_le_card fun r hr ↦ by
            have hr' : ¬GoodAt r A y := (mem_filter.mp hr).2; simp only [GoodAt] at hr'
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩; by_contra h0; exact hr' fun _ ↦ h0
      _ ≤ n + g := by
            let f : (Fin n ⊕ Fin g) ↪ Fin (n + g) :=
              ⟨fun a ↦ ⟨widx a, widx_lt a⟩, fun a b h ↦ widx_injective (congrArg Fin.val h)⟩
            have h := card_filter_sum_pow_eq_zero_le (F := Seed ℓ) (hA.map (f := f))
            simp only [Finset.sum_map, f] at h; exact h.trans (Nat.sub_le _ _)
  · have hno : ¬∃ a ∈ A, y a = true := by
      simpa [Finset.filter_eq_empty_iff] using Finset.not_nonempty_iff_eq_empty.mp hA
    have hall : ∀ r : Seed ℓ, GoodAt r A y := fun _ h ↦ absurd h hno
    simp [hall]
open scoped Classical in
private lemma card_not_good_le {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (x : BitString n) :
    letI : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
    #{r : Seed ℓ | ¬Good C x r} ≤ C.size * (2 * (n + C.size)) := by
  let _ : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
  calc #{r : Seed ℓ | ¬Good C x r}
      ≤ #((univ : Finset (Fin C.size)).biUnion fun k ↦
          ({r : Seed ℓ | ¬GoodAt r (gateInputs C k) (traceVal C x)} : Finset (Seed ℓ)) ∪
          ({r : Seed ℓ | ¬GoodAt r (gateInputs C k) (fun a ↦ !traceVal C x a)} :
            Finset (Seed ℓ))) := card_le_card fun r hr ↦ by
          simpa only [Good, mem_biUnion, mem_union, mem_filter, mem_univ, true_and, not_forall,
            not_and_or] using hr
    _ ≤ ∑ _k : Fin C.size, 2 * (n + C.size) :=
        card_biUnion_le.trans (sum_le_sum fun _ _ ↦ (card_union_le _ _).trans <|
          (add_le_add (card_not_goodAt_le _ _) (card_not_goodAt_le _ _)).trans_eq (two_mul _).symm)
    _ = C.size * (2 * (n + C.size)) := by simp
private lemma dvd_iff_forall_relDiv_dvd_choose {m d c : ℕ} (hm : 0 < m) (hd : 1 ≤ d)
    (hdvd : d ∣ m) :
    d ∣ c ↔ ∀ pi ∈ relDiv m d, (pi.1 : ℕ) ∣ c.choose ((pi.1 : ℕ) ^ (pi.2 : ℕ)) := by
  refine ⟨fun hdc pi hpi ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨hp, hpow⟩ := (mem_filter.mp hpi).2
    exact (PaperLib.NumberTheory.prime_pow_dvd_iff_forall_prime_dvd_choose hp).mp
      (hpow.trans hdc) (pi.2 : ℕ) (Nat.lt_succ_self _)
  · by_cases hc : c = 0
    · simp [hc]
    · rw [← Nat.factorization_le_iff_dvd (by omega) hc]
      intro p
      by_cases hp : p.Prime
      · rw [← hp.pow_dvd_iff_le_factorization hc,
          PaperLib.NumberTheory.prime_pow_dvd_iff_forall_prime_dvd_choose hp]
        intro j hj
        have hpow_d : p ^ (j + 1) ∣ d := (Nat.pow_dvd_pow p hj).trans (Nat.ordProj_dvd d p)
        have hpow_le : p ^ (j + 1) ≤ m := Nat.le_of_dvd hm (hpow_d.trans hdvd)
        have hp_lt : p < m + 1 := by
          have hle : p ≤ p ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) p; omega
        have hj_lt : j < m + 1 := by
          have h1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
          have h2 : 2 ^ (j + 1) ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.two_le _; omega
        exact hall (⟨p, hp_lt⟩, ⟨j, hj_lt⟩) (mem_filter.mpr ⟨mem_univ _, hp, hpow_d⟩)
      · simp [Nat.factorization_eq_zero_of_not_prime d hp]
private lemma bitVal_emod_ne_zero_iff {p : ℕ} (hp : 2 ≤ p) (b : Bool) :
    bitVal ℤ b % (p : ℤ) ≠ 0 ↔ b = true := by
  cases b
  · simp [bitVal]
  · simp only [bitVal, ↓reduceIte, iff_true]
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < p))]; norm_num
private lemma wireEvalSlot_eq_wireVal {n m k : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (x : BitString n) (hk : k ≤ C.size) (u : CircuitSlot n C.size m → Bool) {d : ℕ}
    (hu : ∀ a, slotDepth C a ≤ d → u (.inl a) = traceVal C x a)
    (w : BooleanCircuit.Wire (Fin n) k) (hw : C.wireDepth hk w ≤ d) :
    wireEvalSlot hk u w = C.wireVal x hk w := by
  cases w with
  | const _ => simp [wireEvalSlot]
  | input i => simpa [wireEvalSlot, traceVal] using hu (.inl i) (by simp [slotDepth])
  | gate j =>
      have hj : C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ≤ d := by
        simpa [BooleanCircuit.ModCircuit.wireDepth_def] using hw
      simpa [wireEvalSlot, traceVal] using hu (.inr ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) hj
private lemma wireVal_eq_traceVal_of_wireToIdx {n m k : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (x : BitString n) (hk : k ≤ C.size) {w : BooleanCircuit.Wire (Fin n) k}
    {a : Fin n ⊕ Fin C.size} (h : wireToIdx hk w = some a) :
    C.wireVal x hk w = traceVal C x a := by
  cases w with
  | const _ => simp [wireToIdx] at h
  | input _ => simp only [wireToIdx, Option.some.injEq] at h; subst h; simp [traceVal]
  | gate _ => simp only [wireToIdx, Option.some.injEq] at h; subst h; simp [traceVal]
private lemma run_digitLayers_inl {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) (u : CircuitSlot n C.size m → Bool)
    (a : Fin n ⊕ Fin C.size) :
    ModPolyLayer.run (ps.map fun p₀ ↦ (⟨p₀, digitQ C p₀⟩ : ModPolyLayer _)) u (.inl a) =
      u (.inl a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [List.map_cons, ModPolyLayer.run_cons, Bool.eq_iff_iff, ModPolyLayer.step_eq_true_iff]
      simp only [digitQ]
      rw [bitVal_emod_ne_zero_iff (hps p List.mem_cons_self),
        ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq)]
private lemma run_digitLayers_inr_modZero {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) (hnodup : ps.Nodup) (u : CircuitSlot n C.size m → Bool)
    (k : Fin C.size) {d : ℕ} {hd : 1 ≤ d} {hdvd : d ∣ m}
    {s : Finset (BooleanCircuit.Wire (Fin n) k.val)}
    (hgate : C.gates k = .modZero d hd hdvd s)
    {pi : Fin (m + 1) × Fin (m + 1)} (hpi : pi ∈ relDiv m d) (hmem : (pi.1 : ℕ) ∈ ps) :
    ModPolyLayer.run (ps.map fun p₀ ↦ (⟨p₀, digitQ C p₀⟩ : ModPolyLayer _)) u (.inr (k, pi)) =
      decide (digitPoly (Nat.le_of_lt k.isLt) s ((pi.1 : ℕ) ^ (pi.2 : ℕ)) u %
        ((pi.1 : ℕ) : ℤ) ≠ 0) := by
  induction ps with
  | nil => simp at hmem
  | cons p ps ih =>
      rw [List.nodup_cons] at hnodup; simp only [List.mem_cons] at hmem
      rw [List.map_cons, ModPolyLayer.run_cons, Bool.eq_iff_iff, ModPolyLayer.step_eq_true_iff,
        decide_eq_true_eq]
      rcases hmem with rfl | hmem'
      · simp only [digitQ, hgate, true_and, hpi, ↓reduceIte]
        have heq_u : ∀ w : BooleanCircuit.Wire (Fin n) k.val,
            wireEvalSlot (Nat.le_of_lt k.isLt)
              (ModPolyLayer.run (ps.map fun p₀ ↦ ⟨p₀, digitQ C p₀⟩) u) w =
              wireEvalSlot (Nat.le_of_lt k.isLt) u w := fun w ↦ by
          cases w with
          | const _ => rfl
          | input i =>
              exact run_digitLayers_inl C ps (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) u
                (.inl i)
          | gate j =>
              exact run_digitLayers_inl C ps (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) u
                (.inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
        have hpoly : digitPoly (Nat.le_of_lt k.isLt) s ((pi.1 : ℕ) ^ (pi.2 : ℕ))
            (ModPolyLayer.run (ps.map fun p₀ ↦ ⟨p₀, digitQ C p₀⟩) u) =
            digitPoly (Nat.le_of_lt k.isLt) s ((pi.1 : ℕ) ^ (pi.2 : ℕ)) u :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun w _ ↦ by rw [heq_u w]
        rw [hpoly]
      · have hne : (pi.1 : ℕ) ≠ p := fun h ↦ hnodup.1 (h ▸ hmem')
        simp only [digitQ, hgate, hne, false_and, ↓reduceIte]
        rw [bitVal_emod_ne_zero_iff (hps p List.mem_cons_self),
          ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) hnodup.2 hmem', decide_eq_true_eq]
private lemma orTest_good_iff {n g ℓ : ℕ} {r : Seed ℓ} {A : Finset (Fin n ⊕ Fin g)}
    {y : Fin n ⊕ Fin g → Bool} (hgood : GoodAt r A y) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    orTest (binaryFieldBasis (κ := 2 * ℓ + 2) (by omega)) (fun a ↦ r ^ widx a) A y % 2 ≠ 0 ↔
      ∃ a ∈ A, y a = true := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orTest_emod_two_ne_zero_iff]
  refine ⟨fun hne ↦ ?_, hgood⟩
  by_contra hno
  exact hne (by simp [filter_eq_empty_iff.mpr fun a ha htr ↦ hno ⟨a, ha, htr⟩])
private lemma finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]
private lemma finset_inf_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ a ∈ s, f a = true := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]
private def initSlot {n g m : ℕ} (x : BitString n) : CircuitSlot n g m → Bool
  | .inl (.inl i) => x i | .inl (.inr _) => false | .inr _ => false

private lemma wiresOK_run_towerS {n m ℓ : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (hm : 0 < m) (x : BitString n) {r : Seed ℓ} (hr : Good C x r) (d : ℕ) :
    ∀ a : Fin n ⊕ Fin C.size, slotDepth C a ≤ d →
      ModPolyLayer.run ((towerS C ℓ d).map fun L ↦ L.atSeed r) (initSlot x) (.inl a) =
        traceVal C x a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d with
  | zero =>
      intro a ha
      cases a with
      | inl _ => rfl
      | inr k =>
          have hpos : 1 ≤ C.gateDepth k := by
            rw [BooleanCircuit.ModCircuit.gateDepth_eq]; cases C.gates k <;> simp
          exact absurd ha (by simp only [slotDepth]; omega)
  | succ d ih =>
      set u := ModPolyLayer.run ((towerS C ℓ d).map fun L ↦ L.atSeed r) (initSlot x)
      have hps : ∀ p ∈ primesLe m, 2 ≤ p := fun p hp ↦ (mem_primesLe.mp hp).2.two_le
      set u' := ModPolyLayer.run
        ((primesLe m).map fun p₀ ↦ (⟨p₀, digitQ C p₀⟩ : ModPolyLayer _)) u
      have hu'd : ∀ b, slotDepth C b ≤ d → u' (.inl b) = traceVal C x b := fun b hb ↦ by
        dsimp only [u']; rw [run_digitLayers_inl C (primesLe m) hps u b, ih b hb]
      intro a ha
      have hrun : ModPolyLayer.run ((towerS C ℓ (d + 1)).map fun L ↦ L.atSeed r) (initSlot x) =
          (⟨2, combineQ C r⟩ : ModPolyLayer _).step u' := by
        simp only [towerS, List.map_append, ModPolyLayer.run_append, macroS, List.map_cons,
          List.map_map, ModPolyLayer.run_cons, SLayer.atSeed, u, u', Function.comp_def]
      rw [hrun, Bool.eq_iff_iff, ModPolyLayer.step_eq_true_iff]
      simp only [Nat.cast_ofNat]
      cases a with
      | inl i =>
          simp only [combineQ]
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, bitVal_emod_ne_zero_iff (by omega),
            hu'd (.inl i) (by simp [slotDepth])]
      | inr k =>
          have hk : k.val ≤ C.size := Nat.le_of_lt k.isLt
          have hdk : C.gateDepth k ≤ d + 1 := ha
          have hsup_wd : ∀ (s : Finset (BooleanCircuit.Wire (Fin n) k.val)),
              (s.sup fun w ↦ w.depthVal fun j : Fin k.val ↦
                C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) + 1 ≤ d + 1 →
              ∀ w ∈ s, C.wireDepth hk w ≤ d := fun s hs w hw ↦ by
            rw [BooleanCircuit.ModCircuit.wireDepth_def]
            have hle : w.depthVal (fun j : Fin k.val ↦
                C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) ≤
                s.sup fun w' ↦ w'.depthVal fun j : Fin k.val ↦
                  C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := Finset.le_sup hw
            omega
          simp only [combineQ, traceVal]; rw [BooleanCircuit.ModCircuit.gateVal_eq]; unfold gatePoly
          cases hg : C.gates k with
          | compl w =>
              dsimp only
              have hwd : C.wireDepth hk w ≤ d := by
                rw [BooleanCircuit.ModCircuit.gateDepth_eq, hg,
                  BooleanCircuit.ModGate.depthVal_compl] at hdk
                rw [BooleanCircuit.ModCircuit.wireDepth_def]; exact Nat.le_of_succ_le_succ hdk
              simp only [BooleanCircuit.ModGate.evalVal_compl,
                ← BooleanCircuit.ModCircuit.wireVal_def C x hk]
              rw [wireEvalSlot_eq_wireVal C x hk u' hu'd w hwd]
              cases C.wireVal x hk w <;> simp [bitVal]
          | sup s =>
              dsimp only
              have hwd := hsup_wd s (by
                rw [BooleanCircuit.ModCircuit.gateDepth_eq, hg] at hdk; simpa using hdk)
              simp only [BooleanCircuit.ModGate.evalVal_sup,
                ← BooleanCircuit.ModCircuit.wireVal_def C x hk]
              split_ifs with hc
              · rw [finset_sup_bool_eq_true]
                exact iff_of_true (by norm_num) ⟨.const true, hc, by simp⟩
              · have hcongr : ∀ b ∈ nonConstWires hk s, u' (.inl b) = traceVal C x b :=
                  fun b hb ↦ by
                    obtain ⟨w, hws, hwidx⟩ := (mem_nonConstWires hk s b).mp hb
                    rw [← wireEvalSlot_eq_of_wireToIdx hk u' hwidx,
                      wireEvalSlot_eq_wireVal C x hk u' hu'd w (hwd w hws),
                      wireVal_eq_traceVal_of_wireToIdx C x hk hwidx]
                rw [orTest_congr _ _ _ hcongr,
                  orTest_good_iff (by simpa [Good, gateInputs, hg] using (hr k).1),
                  finset_sup_bool_eq_true]
                refine ⟨fun ⟨b, hb, hbtr⟩ ↦ ?_, fun ⟨w, hws, hwtr⟩ ↦ ?_⟩
                · obtain ⟨w, hws, hwidx⟩ := (mem_nonConstWires hk s b).mp hb
                  exact ⟨w, hws, (wireVal_eq_traceVal_of_wireToIdx C x hk hwidx).trans hbtr⟩
                · cases w with
                  | const b => cases b <;> [simp at hwtr; exact absurd hws hc]
                  | input i =>
                      exact ⟨.inl i, (mem_nonConstWires hk s _).mpr ⟨.input i, hws, rfl⟩,
                        by simpa [traceVal] using hwtr⟩
                  | gate j =>
                      exact ⟨.inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩,
                        (mem_nonConstWires hk s _).mpr ⟨.gate j, hws, rfl⟩,
                        by simpa [traceVal] using hwtr⟩
          | inf s =>
              dsimp only
              have hwd := hsup_wd s (by
                rw [BooleanCircuit.ModCircuit.gateDepth_eq, hg] at hdk; simpa using hdk)
              simp only [BooleanCircuit.ModGate.evalVal_inf,
                ← BooleanCircuit.ModCircuit.wireVal_def C x hk]
              split_ifs with hc
              · rw [finset_inf_bool_eq_true]
                exact iff_of_false (by norm_num) fun hall ↦ by
                  have := hall (.const false) hc; simp at this
              · have hcongr : ∀ b ∈ nonConstWires hk s, (!u' (.inl b)) = !traceVal C x b :=
                  fun b hb ↦ by
                    obtain ⟨w, hws, hwidx⟩ := (mem_nonConstWires hk s b).mp hb
                    congr 1; rw [← wireEvalSlot_eq_of_wireToIdx hk u' hwidx,
                      wireEvalSlot_eq_wireVal C x hk u' hu'd w (hwd w hws),
                      wireVal_eq_traceVal_of_wireToIdx C x hk hwidx]
                rw [orTest_congr _ _ _ hcongr]
                have h1sub : ∀ z : ℤ, (1 - z) % 2 ≠ 0 ↔ ¬(z % 2 ≠ 0) := fun z ↦ by omega
                rw [h1sub, orTest_good_iff (by simpa [Good, gateInputs, hg] using (hr k).2),
                  finset_inf_bool_eq_true]
                refine ⟨fun hno w hws ↦ ?_, fun hall ⟨b, hb, hbtr⟩ ↦ ?_⟩
                · cases w with
                  | const b => cases b <;> [exact absurd hws hc; simp]
                  | input i =>
                      by_contra hf
                      have hf' : (!traceVal C x (.inl i)) = true := by
                        rw [Bool.not_eq_true', Bool.eq_false_iff]; simpa [traceVal] using hf
                      exact hno ⟨.inl i, (mem_nonConstWires hk s _).mpr ⟨.input i, hws, rfl⟩, hf'⟩
                  | gate j =>
                      by_contra hf
                      have hf' : (!traceVal C x (.inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) =
                          true := by
                        rw [Bool.not_eq_true', Bool.eq_false_iff]; simpa [traceVal] using hf
                      exact hno ⟨.inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩,
                        (mem_nonConstWires hk s _).mpr ⟨.gate j, hws, rfl⟩, hf'⟩
                · obtain ⟨w, hws, hwidx⟩ := (mem_nonConstWires hk s b).mp hb
                  have := (wireVal_eq_traceVal_of_wireToIdx C x hk hwidx).symm.trans (hall w hws)
                  simp [this] at hbtr
          | modZero d₀ hd₀ hdvd₀ s =>
              dsimp only
              have hwd := hsup_wd s (by
                rw [BooleanCircuit.ModCircuit.gateDepth_eq, hg] at hdk; simpa using hdk)
              simp only [BooleanCircuit.ModGate.evalVal_modZero,
                ← BooleanCircuit.ModCircuit.wireVal_def C x hk]
              let cnt := (s.filter fun w ↦ C.wireVal x hk w = true).card
              have hcnt_eq : (s.filter fun w ↦ wireEvalSlot hk u w = true).card = cnt := by
                congr 1; exact Finset.filter_congr fun w hw ↦ by
                  rw [wireEvalSlot_eq_wireVal C x hk u ih w (hwd w hw)]
              have hprod_iff : (∏ pi ∈ relDiv m d₀, (1 - bitVal ℤ (u' (.inr (k, pi))))) % 2 ≠ 0 ↔
                  ∀ pi ∈ relDiv m d₀, u' (.inr (k, pi)) = false := by
                by_cases hall : ∀ pi ∈ relDiv m d₀, u' (.inr (k, pi)) = false
                · have hp1 : ∏ pi ∈ relDiv m d₀, (1 - bitVal ℤ (u' (.inr (k, pi)))) = 1 :=
                    Finset.prod_eq_one fun pi hpi ↦ by simp [hall pi hpi, bitVal]
                  exact iff_of_true (by rw [hp1]; norm_num) hall
                · push Not at hall; obtain ⟨pi, hpi, hne⟩ := hall
                  have hp0 : ∏ pi' ∈ relDiv m d₀, (1 - bitVal ℤ (u' (.inr (k, pi')))) = 0 :=
                    Finset.prod_eq_zero hpi (by simp [Bool.eq_true_of_not_eq_false hne, bitVal])
                  simp only [hp0, Int.zero_emod, ne_eq, not_true_eq_false, false_iff, not_forall]
                  exact ⟨pi, hpi, hne⟩
              have hpi_iff : ∀ pi ∈ relDiv m d₀,
                  u' (.inr (k, pi)) = false ↔
                    (pi.1 : ℕ) ∣ cnt.choose ((pi.1 : ℕ) ^ (pi.2 : ℕ)) := fun pi hpi ↦ by
                have hpmem : (pi.1 : ℕ) ∈ primesLe m :=
                  mem_primesLe.mpr ⟨pi.1.isLt, (mem_filter.mp hpi).2.1⟩
                dsimp only [u']
                rw [run_digitLayers_inr_modZero C (primesLe m) hps
                  ((List.nodup_range).filter _) u k hg hpi hpmem,
                  digitPoly_eq_choose hk s _ u, hcnt_eq]
                simp only [decide_eq_false_iff_not, not_not, ← Int.natCast_emod,
                  Int.natCast_eq_zero, Nat.dvd_iff_mod_eq_zero]
              rw [decide_eq_true_eq, hprod_iff, ← Nat.dvd_iff_mod_eq_zero,
                dvd_iff_forall_relDiv_dvd_choose hm hd₀ hdvd₀]
              exact forall₂_congr hpi_iff

private lemma card_seed_slot_lt {n g m ℓ : ℕ} (hN : n + g < 2 ^ ℓ) :
    letI : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
    Fintype.card (Seed ℓ × CircuitSlot n g m) < 2 ^ (3 * ℓ + 2 + (m + 1) ^ 2) := by
  let _ : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
  set a := (m + 1) ^ 2 with ha
  have hslot : Fintype.card (CircuitSlot n g m) = n + g + g * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ha, sq]
  have hlt : n + g + g * a < 2 ^ ℓ * 2 ^ a := by
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hN (Nat.two_pow_pos a))
    have hga : g * a ≤ (n + g) * a := Nat.mul_le_mul_right a (Nat.le_add_left g n)
    have h2a : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n + g + g * a ≤ (n + g) * (a + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ (n + g) * 2 ^ a := Nat.mul_le_mul_left (n + g) h2a
  rw [Fintype.card_prod, hslot, binaryField_card (by omega)]
  exact (Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)).trans_eq (by ring)

private def slotInput {n g m ℓ : ℕ} : Seed ℓ × CircuitSlot n g m → Option (Fin n)
  | (_, .inl (.inl i)) => some i | (_, .inl (.inr _)) => none | (_, .inr _) => none
private lemma slotInput_elim {n g m ℓ : ℕ} (x : BitString n) (t : Seed ℓ × CircuitSlot n g m) :
    (slotInput t).elim false x = initSlot x t.2 := by rcases t with ⟨_, (_ | _) | _⟩ <;> rfl

/-! ### Torus degree upper bounds for `ACC⁰` and Barrington's conjecture -/

/-- Explicit torus degree upper bound for a single modular circuit `C` (`m > 0`) at error
`2 ^ (-e)`: `torusDegree (2 ^ (-e)) C.eval ≤ (4 * B) ^ (5 ^ (C.depth * (m + 2)))` where
`B = 4 * ((m + 1) ^ 2 + ⌊log₂ (n + C.size)⌋ + e + C.depth * (m + 2) + 2)`. -/
theorem torusDegree_circuit_le {n m : ℕ} (C : BooleanCircuit.ModCircuit (Fin n) m)
    (hm : 0 < m) (e : ℕ) :
    torusDegree (((2 : ℝ) ^ e)⁻¹) C.eval ≤
      (4 * (4 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2))) ^
        (5 ^ (C.depth * (m + 2))) := by
  classical
  cases hout : C.output with
  | const b =>
      have hev : C.eval = fun _ ↦ b :=
        funext fun _ ↦ by simp [BooleanCircuit.ModCircuit.eval_def, hout]
      exact hev ▸ (torusDegree_le_of_mem_lowDegree
        (const_mem_lowDegree (R := ℝ) (ι := Fin n) 0 (bitVal ℝ b / 2))
        fun _ ↦ ⟨0, by simp⟩).trans (Nat.zero_le _)
  | input i =>
      have hev : C.eval = fun x ↦ x i :=
        funext fun _ ↦ by simp [BooleanCircuit.ModCircuit.eval_def, hout]
      have hdeg : (fun x : BitString n ↦ bitVal ℝ (x i) / 2) ∈ lowDegree ℝ (Fin n) 1 :=
        (show (fun x : BitString n ↦ bitVal ℝ (x i) / 2) =
            (1 / 2 : ℝ) • fun x : BitString n ↦ bitVal ℝ (x i) from
          funext fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]) ▸
          Submodule.smul_mem _ _ (bitVal_mem_lowDegree i)
      exact hev ▸ (torusDegree_le_of_mem_lowDegree hdeg fun _ ↦ ⟨0, by simp⟩).trans
        (Nat.one_le_pow _ _ (by omega))
  | gate kout =>
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set ℓ : ℕ := Nat.log 2 (n + C.size) + e + 2
      let _ : Fintype (Seed ℓ) := binaryFieldFintype (2 * ℓ + 2)
      have hN := Nat.lt_pow_succ_log_self one_lt_two (n + C.size)
      have hNℓ : n + C.size < 2 ^ ℓ := hN.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      set B : ℕ := 4 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2)
      let Ls := (towerS C ℓ C.depth).map SLayer.lift
      have hlen : Ls.length ≤ C.depth * (m + 2) := by
        simp only [Ls, List.length_map, length_towerS]
        have hpl : (primesLe m).length ≤ m + 1 :=
          (List.length_filter_le _ _).trans (List.length_range).le
        exact Nat.mul_le_mul_left _ (by omega)
      have hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ B ∧
          ∀ t, L.q t ∈ lowDegree ℤ (Seed ℓ × CircuitSlot n C.size m) B := fun L hL ↦ by
        obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
        obtain ⟨hp, hpM, hq⟩ := layer_ok C hm (mem_macroS_of_mem_towerS C hL₀)
        have hmB : m + 2 ≤ B := by
          have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow two_ne_zero _; omega
        exact ⟨hp, hpM.trans hmB, SLayer.lift_mem_lowDegree L₀ fun r s ↦
          lowDegree_mono (by omega) (hq r s)⟩
      have hT : Fintype.card (Seed ℓ × CircuitSlot n C.size m) + 1 ≤ 2 ^ B :=
        (card_seed_slot_lt (m := m) hNℓ).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      let Gtop : Multiset (Finset (Seed ℓ × CircuitSlot n C.size m)) :=
        (univ : Finset (Seed ℓ)).val.map fun r ↦ {(r, .inl (.inr kout))}
      have hF : ∀ U ∈ Gtop, #U ≤ B := fun U hU ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hU; simp only [card_singleton]; omega
      have hS : Multiset.card Gtop ≤ 2 ^ B := by
        simp only [Gtop, Multiset.card_map]; change Fintype.card (Seed ℓ) ≤ 2 ^ B
        rw [binaryField_card (by omega)]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      let α : ℝ := ((2 : ℝ) * (Fintype.card (Seed ℓ) : ℝ))⁻¹
      obtain ⟨p, hp_deg, hp_approx⟩ :=
        torus_collapse_run Gtop Ls B (by omega) hLs hT hF hS α (e + 1) (by omega)
      let psi : BitString n → (Seed ℓ × CircuitSlot n C.size m → Bool) :=
        fun x t ↦ (slotInput t).elim false x
      have hpsi : ∀ t, (fun x : BitString n ↦ bitVal ℝ (psi x t)) ∈ lowDegree ℝ (Fin n) 1 := by
        intro t
        cases h : slotInput t with
        | none => simpa [psi, h, bitVal] using const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 0
        | some i => simpa [psi, h] using bitVal_mem_lowDegree (R := ℝ) i
      have hpx_deg : (fun x ↦ p (psi x)) ∈ lowDegree ℝ (Fin n)
          ((4 * B) ^ (5 ^ (C.depth * (m + 2)))) :=
        lowDegree_mono (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hlen))
          (comp_mem_lowDegree hpsi hp_deg)
      refine torusDegree_le_of_mem_lowDegree hpx_deg fun x ↦ ?_
      obtain ⟨z, hz⟩ := hp_approx (psi x)
      refine ⟨z, ?_⟩
      set fx : Bool := C.eval x
      have hgood_eq : ∀ r : Seed ℓ, Good C x r →
          ModPolyLayer.run Ls (psi x) (r, .inl (.inr kout)) = fx := fun r hr ↦ by
        have h1 : ModPolyLayer.run Ls (psi x) (r, .inl (.inr kout)) =
            ModPolyLayer.run ((towerS C ℓ C.depth).map fun L ↦ L.atSeed r)
              (initSlot x) (.inl (.inr kout)) := by
          simpa only [Ls, psi, slotInput_elim] using
            SLayer.run_lift (towerS C ℓ C.depth) (psi x) r (.inl (.inr kout))
        have hfx : fx = C.gateVal x kout := by simp [fx, BooleanCircuit.ModCircuit.eval_def, hout]
        have hd : C.gateDepth kout = C.depth := by
          simp [BooleanCircuit.ModCircuit.depth_def, BooleanCircuit.ModCircuit.wireDepth_def, hout]
        rw [h1, hfx]
        exact wiresOK_run_towerS C hm x hr C.depth (.inr kout) (by simp [slotDepth, hd])
      have hbad_card : #{r : Seed ℓ | ¬Good C x r} * 2 ^ (e + 1) ≤ Fintype.card (Seed ℓ) := by
        rw [binaryField_card (by omega)]
        have h1 := card_not_good_le (ℓ := ℓ) C x
        have h2 : C.size * (2 * (n + C.size)) ≤ 2 * (n + C.size) ^ 2 := by nlinarith
        have h3 := Nat.pow_le_pow_left hN.le 2
        have hpow : (2 * (2 ^ (Nat.log 2 (n + C.size) + 1)) ^ 2) * 2 ^ (e + 1) =
            2 ^ (2 * Nat.log 2 (n + C.size) + e + 4) := by
          rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
        exact ((Nat.mul_le_mul_right _ (h1.trans (h2.trans (Nat.mul_le_mul_left 2 h3)))).trans_eq
          hpow).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcount_top : gatesCount Gtop (ModPolyLayer.run Ls (psi x)) =
          #{r : Seed ℓ | ModPolyLayer.run Ls (psi x) (r, .inl (.inr kout)) = true} := by
        have hz : (gatesCount Gtop (ModPolyLayer.run Ls (psi x)) : ℤ) =
            (#{r : Seed ℓ | ModPolyLayer.run Ls (psi x) (r, .inl (.inr kout)) = true} : ℤ) := by
          rw [natCast_gatesCount_eq_sum, Finset.card_filter]
          simp [Gtop, monomial, bitVal]
        exact_mod_cast hz
      have hseed_err :
          |α * (gatesCount Gtop (ModPolyLayer.run Ls (psi x)) : ℝ) - bitVal ℝ fx / 2| ≤
            ((2 : ℝ) ^ (e + 1))⁻¹ := by
        rw [hcount_top]
        set M_seed : ℕ := Fintype.card (Seed ℓ)
        have hM_pos : (0 : ℝ) < (M_seed : ℝ) := by
          rw [show M_seed = 2 ^ (2 * ℓ + 2) from binaryField_card (by omega)]; positivity
        set cnt : ℕ := #{r : Seed ℓ | ModPolyLayer.run Ls (psi x) (r, .inl (.inr kout)) = true}
        set bad : ℕ := #{r : Seed ℓ | ¬Good C x r}
        have hsplit : #{r : Seed ℓ | Good C x r} + bad = M_seed := by
          simpa [bad, M_seed] using
            card_filter_add_card_filter_not (s := (univ : Finset (Seed ℓ))) (Good C x)
        have hcnt_diff : |(cnt : ℝ) - bitVal ℝ fx * (M_seed : ℝ)| ≤ (bad : ℝ) := by
          cases hfx : fx with
          | false =>
              have hle : cnt ≤ bad := card_le_card fun r hr ↦ by
                simp only [mem_filter, mem_univ, true_and] at hr ⊢
                intro hg; have := hgood_eq r hg; rw [hfx, hr] at this; exact Bool.noConfusion this
              simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
              rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hle
          | true =>
              have hge : #{r : Seed ℓ | Good C x r} ≤ cnt := card_le_card fun r hr ↦ by
                simp only [mem_filter, mem_univ, true_and] at hr ⊢; rw [hgood_eq r hr, hfx]
              have h1 : (M_seed : ℝ) - (bad : ℝ) ≤ (cnt : ℝ) := by
                exact_mod_cast (by omega : (M_seed : ℤ) - bad ≤ cnt)
              have h2 : (cnt : ℝ) ≤ (M_seed : ℝ) := by exact_mod_cast card_le_univ _
              simp only [bitVal, ↓reduceIte, one_mul, abs_le]; constructor <;> linarith
        have halg : α * (cnt : ℝ) - bitVal ℝ fx / 2 =
            ((cnt : ℝ) - bitVal ℝ fx * (M_seed : ℝ)) / (2 * (M_seed : ℝ)) := by
          simp only [α, M_seed]; field_simp
        rw [halg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (M_seed : ℝ))]
        have hbad_real : (bad : ℝ) * (2 : ℝ) ^ (e + 1) ≤ (M_seed : ℝ) := by exact_mod_cast hbad_card
        exact ((div_le_div_of_nonneg_right hcnt_diff (by linarith)).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pos (by linarith))).trans
          (by rw [div_le_iff₀ hM_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hbad_real)
      calc |p (psi x) - bitVal ℝ fx / 2 - (z : ℝ)|
          = |(p (psi x) - α * (gatesCount Gtop (ModPolyLayer.run Ls (psi x)) : ℝ) - (z : ℝ)) +
              (α * (gatesCount Gtop (ModPolyLayer.run Ls (psi x)) : ℝ) - bitVal ℝ fx / 2)| := by
            ring_nf
        _ ≤ ((2 : ℝ) ^ (e + 1))⁻¹ + ((2 : ℝ) ^ (e + 1))⁻¹ :=
            (abs_add_le _ _).trans (add_le_add hz hseed_err)
        _ = ((2 : ℝ) ^ e)⁻¹ := by rw [pow_succ]; field_simp; ring

/-- **Bhrushundi–Hosseini–Lovett–Rao Theorem for `ACC⁰`** (ITCS 2019, Corollary 20). Every
Boolean function family `F` in `ACC⁰` has polylogarithmic torus approximation degree at arbitrary
inverse-polynomial error: for every exponent `k : ℕ`, there exists a constant `c : ℕ` such that
for all `n ≥ 1` and every `ε ≥ 1 / n ^ k`,
`torusDegree ε (F n) ≤ (c * (Nat.log 2 n + 1)) ^ c`. -/
theorem exists_polylog_torusDegree_of_mem_ACC0 {F : (n : ℕ) → BooleanFunction n}
    (hF : BooleanCircuit.InACC0 F) (k : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, ((n : ℝ) ^ k)⁻¹ ≤ ε →
      torusDegree ε (F n) ≤ (c * (Nat.log 2 n + 1)) ^ c := by
  obtain ⟨m, d, C_sz, deg, hm2, hC⟩ := BooleanCircuit.inACC0_iff.mp hF
  have hm : 0 < m := by omega
  let a : ℕ := Nat.log 2 (C_sz + 1) + deg + 2
  let K : ℕ := max (16 * ((m + 1) ^ 2 + a + k + d * (m + 2) + 2)) (5 ^ (d * (m + 2)))
  refine ⟨K, fun n hn ε hε ↦ ?_⟩
  obtain ⟨C, hd, hsz, hcomp⟩ := hC n
  let L_log : ℕ := Nat.log 2 n + 1; have hL_pos : 1 ≤ L_log := Nat.succ_pos _
  let e : ℕ := k * L_log
  have h2e_le : ((2 : ℝ) ^ e)⁻¹ ≤ ε := le_trans (inv_anti₀ (by positivity) <| by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le k).trans_eq
      (by simp [e, L_log, ← pow_mul, mul_comm])) hε
  refine (torusDegree_antitone (by positivity) h2e_le (F n)).trans ?_
  rw [← (funext (BooleanCircuit.ModCircuit.computes_iff.mp hcomp) : C.eval = F n)]
  refine (torusDegree_circuit_le C hm e).trans ?_
  have hlog : Nat.log 2 (n + C.size) ≤ a * L_log := by
    have hn1 : n + 1 ≤ 2 ^ L_log := Nat.lt_pow_succ_log_self one_lt_two n
    have hC1 := Nat.lt_pow_succ_log_self one_lt_two (C_sz + 1)
    have h1 : n + C.size ≤ (C_sz + 1) * (n + 1) ^ (deg + 1) :=
      (Nat.add_le_add ((Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero deg) (n + 1)))
        (hsz.trans (Nat.mul_le_mul_left C_sz
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ deg))))).trans_eq
        (by simp only [Nat.succ_eq_add_one]; ring)
    have h2 : (n + 1) ^ (deg + 1) ≤ 2 ^ ((deg + 1) * L_log) :=
      (Nat.pow_le_pow_left hn1 (deg + 1)).trans_eq (by rw [← pow_mul, mul_comm])
    have hpow_bound : n + C.size < 2 ^ (a * L_log + 1) :=
      ((lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_left (C_sz + 1) h2))
        (Nat.mul_lt_mul_of_pos_right hC1 (Nat.two_pow_pos _))).trans_eq
        (pow_add _ _ _).symm).trans_le (Nat.pow_le_pow_right (by norm_num) <| by
          have hle := Nat.le_mul_of_pos_right (Nat.log 2 (C_sz + 1) + 1) hL_pos
          have : a * L_log = (Nat.log 2 (C_sz + 1) + 1) * L_log + (deg + 1) * L_log := by
            simp only [a]; ring
          omega)
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hpow_bound)
  have hd_le : C.depth * (m + 2) ≤ d * (m + 2) := Nat.mul_le_mul_right _ hd
  have hbase : 4 * (4 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2)) ≤
      K * L_log := by
    have h1 : (m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2 ≤
        ((m + 1) ^ 2 + a + k + d * (m + 2) + 2) * L_log := by
      have h_m := Nat.le_mul_of_pos_right ((m + 1) ^ 2) hL_pos
      have h_d := hd_le.trans (Nat.le_mul_of_pos_right (d * (m + 2)) hL_pos)
      have h_2 := Nat.le_mul_of_pos_right 2 hL_pos; have he' : e = k * L_log := rfl
      calc (m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2
          ≤ (m + 1) ^ 2 * L_log + a * L_log + k * L_log + d * (m + 2) * L_log + 2 * L_log := by
            omega
        _ = ((m + 1) ^ 2 + a + k + d * (m + 2) + 2) * L_log := by ring
    exact (show 4 * (4 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2)) =
        16 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + e + C.depth * (m + 2) + 2) by ring) ▸
      ((Nat.mul_le_mul_left 16 h1).trans_eq (by ring)).trans
        (Nat.mul_le_mul_right L_log (le_max_left _ _))
  exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right
    (Nat.mul_pos (lt_of_lt_of_le (by omega) (le_max_left _ _)) hL_pos)
    ((Nat.pow_le_pow_right (by norm_num) hd_le).trans (le_max_right _ _)))

/-- **Barrington's conjecture** (1989): the `MAJORITY` Boolean function family is not contained in
`ACC⁰`. -/
@[expose]
def BarringtonConjecture : Prop :=
  ¬BooleanCircuit.InACC0 majorityBool

/-- Any super-polylogarithmic lower bound on `torusDegree (ε n) (majorityBool n)` for infinitely
many input lengths `n` at eventually inverse-polynomial error `ε n ≥ 1 / n ^ k` implies
`BarringtonConjecture`. -/
theorem barringtonConjecture_of_not_polylog {k : ℕ} {ε : ℕ → ℝ}
    (hε : ∃ N₀ : ℕ, ∀ n ≥ N₀, ((n : ℝ) ^ k)⁻¹ ≤ ε n)
    (hlb : ∀ c N : ℕ, ∃ n ≥ N,
      (c * (Nat.log 2 n + 1)) ^ c < torusDegree (ε n) (majorityBool n)) :
    BarringtonConjecture := by
  intro hmem
  obtain ⟨c, hc⟩ := exists_polylog_torusDegree_of_mem_ACC0 hmem k
  obtain ⟨N₀, hN₀⟩ := hε
  obtain ⟨n, hn, hlt⟩ := hlb c (max N₀ 1)
  exact not_lt_of_ge (hc n (le_of_max_le_right hn) (ε n) (hN₀ n (le_of_max_le_left hn))) hlt

/-! ### Non-vacuity witnesses -/

example : andBool 2 (fun _ ↦ true) = true ∧ majorityBool 3 (fun _ ↦ true) = true ∧
    torusDegree (1 / 8 : ℝ) (andBool 2) ≤ 30 := by
  refine ⟨by simp [andBool_eq_true_iff], by decide, ?_⟩
  have h := torusDegree_andBool_le_of_pow (n := 2) (κ := 3) (by omega) (ε := 1 / 8) (by norm_num)
  omega

example : ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, ((n : ℝ) ^ 1)⁻¹ ≤ ε →
    torusDegree ε (BooleanFunction.parity (ι := Fin n)) ≤ (c * (Nat.log 2 n + 1)) ^ c :=
  exists_polylog_torusDegree_of_mem_ACC0 BooleanCircuit.parity_in_acc0 1

end TorusPolynomial

end PaperLib
