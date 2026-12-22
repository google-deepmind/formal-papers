module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.Topology.MetricSpace.Sequences
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Bombieri's Upper Bound, Torus Compactness, and Galois-Descent Counting

This module collects the foundational components for Bombieri's proof of the Riemann Hypothesis
for algebraic function fields `F / k` over finite exact constant fields:

* `TauCeti.rationalPlaceCount_le_of_card_eq_sq`: Bombieri's upper bound
  $N_1(F / k) \le r^2 + (3g + 1)r + 2g$ whenever $|k| = r^2$ and $2g + 1 < r$.
* `TauCeti.norm_le_of_sum_pow_le`: torus compactness lemma turning exponential power-sum bounds
  into individual modulus bounds.
* `TauCeti.exists_frobenius_galois_equiv`: cyclic Frobenius generator of $\mathrm{Gal}(L / k)$
  for the splitting field $L$ of $X^{|k|^N} - X$.
* `TauCeti.liftEquiv_constantExtension_bijective`: tensor presentation $L \otimes_k E \simeq E_N$.
* `TauCeti.rationalPlaceCount_fixedField_eq_card_fixed`: bijection between rational places of a
  Galois-descended twist $E_\tau$ and Frobenius-fixed degree-$1$ places of $E_N / L$.
* `TauCeti.card_ramified_rationalPlaces_le` and `TauCeti.galois_twist_arith`: Hurwitz ramification
  counting and integer algebra helpers for the Galois-twist lower bound.
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField TensorProduct

namespace TauCeti

/-! ### 0. Small cardinality helpers -/

section Helpers

lemma finite_bijective_of_injective_of_natCard_eq
    {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  have hc : Fintype.card α = Fintype.card β := by
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩

lemma finite_bijective_of_surjective_of_natCard_eq
    {α β : Type*} [Finite α] [Finite β] {f : α → β}
    (hsurj : Function.Surjective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  have hc : Fintype.card α = Fintype.card β := by
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hc⟩

end Helpers

/-! ### 1. Bombieri's upper bound for function fields over square-order finite fields -/

section BombieriUpperBound

private lemma exists_ringChar_pow_of_card_eq_sq {k : Type*} [Field k] [Finite k] {r : ℕ}
    (hcard : Nat.card k = r ^ 2) :
    ∃ s : ℕ, r = ringChar k ^ s ∧ 0 < r := by
  have _ : Fintype k := Fintype.ofFinite k
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨e, -, he⟩ := FiniteField.card k (ringChar k)
  have hr2 : r ^ 2 = ringChar k ^ (e : ℕ) := by
    rw [← hcard, Nat.card_eq_fintype_card, he]
  have hdvd : r ∣ ringChar k ^ (e : ℕ) := by
    rw [← hr2]; exact dvd_pow_self r (by decide)
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hrpos : 0 < r := by
    rw [hs]; exact pow_pos hp.pos s
  exact ⟨s, hs, hrpos⟩

private lemma exists_pole_basis_at_rational_place
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {Q : Place k F} (hQ : Q.degree = 1) (r : ℕ) :
    ∃ h : Fin r → F, ∀ j : Fin r,
      h j ≠ 0 ∧ Q.ord (h j) = -((2 * genus k F + j.val : ℕ) : ℤ) ∧
        ∀ P : Place k F, P ≠ Q → 0 ≤ P.ord (h j) := by
  classical
  set g := genus k F
  have h1 : ∀ j : Fin r, ∃ x : F,
      x ≠ 0 ∧ Q.ord x = -((2 * g + j.val : ℕ) : ℤ) ∧
        ∀ P : Place k F, P ≠ Q → 0 ≤ P.ord x := by
    intro j
    set n := 2 * g + j.val
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · refine ⟨1, one_ne_zero, ?_, fun P _ ↦ by simp⟩
      simp [hn0]
    · set D₁ : Divisor k F := ((n - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q
      set D₂ : Divisor k F := (n : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q
      have hdeg₁ : Divisor.degree D₁ = ((n - 1 : ℕ) : ℤ) := by
        simp [D₁, Divisor.degree_ofPoint, hQ]
      have hdeg₂ : Divisor.degree D₂ = (n : ℤ) := by
        simp [D₂, Divisor.degree_ofPoint, hQ]
      have hdim₁ := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex (D := D₁) (by rw [hdeg₁]; omega)
      have hdim₂ := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex (D := D₂) (by rw [hdeg₂]; omega)
      rw [hdeg₁] at hdim₁
      rw [hdeg₂] at hdim₂
      have hlt : Divisor.dim D₁ < Divisor.dim D₂ := by omega
      exact Q.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt hlt
  choose h hh using h1
  exact ⟨h, hh⟩

private lemma finset_sum_pow_of_add_pow {F : Type*} [CommSemiring F] {r : ℕ} (hrpos : 0 < r)
    (hadd : ∀ a b : F, (a + b) ^ r = a ^ r + b ^ r)
    {ι : Type*} (S : Finset ι) (u : ι → F) :
    (∑ i ∈ S, u i) ^ r = ∑ i ∈ S, u i ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zero_pow hrpos.ne']
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

/-- **Bombieri's upper bound**: if `F / k` is an algebraic function field over a finite exact
constant field `k` of cardinality `r ^ 2` with `2 * g + 1 < r`, then
`N₁(F / k) ≤ r ^ 2 + (3 * g + 1) * r + 2 * g`. -/
theorem rationalPlaceCount_le_of_card_eq_sq
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {r : ℕ} (hcard : Nat.card k = r ^ 2) (hr : 2 * genus k F + 1 < r) :
    rationalPlaceCount k F ≤ r ^ 2 + (3 * genus k F + 1) * r + 2 * genus k F := by
  classical
  set g := genus k F
  rcases Nat.eq_zero_or_pos (rationalPlaceCount k F) with h0 | hpos
  · omega
  have hfin₁ := finite_setOf_degree_eq_one hF
  have hne₁ : {P : Place k F | P.degree = 1}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : rationalPlaceCount k F = 0 := by simp [rationalPlaceCount_def, hemp]
    omega
  obtain ⟨Q, hQ⟩ := hne₁
  rw [Set.mem_ofPred_eq] at hQ
  obtain ⟨s, hrs, hrpos⟩ := exists_ringChar_pow_of_card_eq_sq hcard
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have _ : CharP F (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k F).injective (ringChar k)
  have _ : ExpChar F (ringChar k) := ExpChar.prime hp
  have hadd_pow (a b : F) : (a + b) ^ r = a ^ r + b ^ r := by
    rw [hrs]; exact add_pow_expChar_pow a b (ringChar k) s
  have hcard_pow (c : k) : c ^ (r ^ 2) = c := by
    have _ : Fintype k := Fintype.ofFinite k
    rw [← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  obtain ⟨h, hh⟩ := exists_pole_basis_at_rational_place hF hex hQ r
  set m : ℕ := r + 3 * g
  set d₀ : ℕ := 2 * g + (r - 1)
  set M : ℕ := m + r * d₀
  set Dm : Divisor k F := (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q
  set Dd₀ : Divisor k F := (d₀ : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q
  set DM : Divisor k F := (M : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q
  have hh_mem (j : Fin r) : h j ∈ riemannRochSpace Dd₀ := by
    obtain ⟨hj0, hjQ, hjP⟩ := hh j
    rw [mem_riemannRochSpace_iff_neg_le_ord hj0]
    intro P
    rcases eq_or_ne P Q with rfl | hPQ
    · rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one, hjQ]
      have : j.val ≤ r - 1 := Nat.le_sub_one_of_lt j.isLt
      omega
    · rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero, neg_zero]
      exact hjP P hPQ
  have hD_eq : Dm + (r : ℤ) • Dd₀ = DM := by
    simp only [Dm, Dd₀, DM, smul_smul, ← add_smul, M]
    push_cast
    rfl
  have hT_mem (f : Fin r → riemannRochSpace Dm) :
      (∑ j : Fin r, (f j : F) * (h j) ^ r) ∈ riemannRochSpace DM := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← hD_eq]
    exact mul_mem_riemannRochSpace_add (f j).property (pow_mem_riemannRochSpace_zsmul (hh_mem j) r)
  let T : (Fin r → riemannRochSpace Dm) →ₗ[k] riemannRochSpace DM :=
    { toFun := fun f ↦ ⟨∑ j : Fin r, (f j : F) * (h j) ^ r, hT_mem f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun c f ↦ Subtype.ext (by
        simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply,
          SetLike.val_smul]) }
  have _ : FiniteDimensional k (riemannRochSpace Dm) := finiteDimensional_riemannRochSpace hF Dm
  have _ : FiniteDimensional k (riemannRochSpace DM) := finiteDimensional_riemannRochSpace hF DM
  have hdeg_Dm : Divisor.degree Dm = (m : ℤ) := by
    simp [Dm, Divisor.degree_ofPoint, hQ]
  have hdeg_DM : Divisor.degree DM = (M : ℤ) := by
    simp [DM, Divisor.degree_ofPoint, hQ]
  have hdim_Dm : (m : ℤ) + 1 - g ≤ Divisor.dim Dm := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF Dm
    rwa [hdeg_Dm] at this
  have hdim_DM : (Divisor.dim DM : ℤ) = (M : ℤ) + 1 - g := by
    have := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := DM) (by rw [hdeg_DM]; omega)
    rwa [hdeg_DM] at this
  have hrank_dom : Module.finrank k (Fin r → riemannRochSpace Dm) = r * Divisor.dim Dm := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Divisor.dim_def]
  have hrank_lt : Module.finrank k (riemannRochSpace DM) <
      Module.finrank k (Fin r → riemannRochSpace Dm) := by
    rw [← Divisor.dim_def, hrank_dom]
    have h1 : (r : ℤ) * ((m : ℤ) + 1 - g) ≤ (r : ℤ) * (Divisor.dim Dm : ℤ) :=
      mul_le_mul_of_nonneg_left hdim_Dm (Int.natCast_nonneg r)
    have hM_eq : (M : ℤ) = (m : ℤ) + (r : ℤ) * (2 * (g : ℤ) + (r : ℤ) - 1) := by
      have : (d₀ : ℤ) = 2 * (g : ℤ) + (r : ℤ) - 1 := by omega
      simp only [M, Nat.cast_add, Nat.cast_mul, this]
    have h2 : (M : ℤ) + 1 - g < (r : ℤ) * ((m : ℤ) + 1 - g) := by
      rw [hM_eq]
      have hm_eq : (m : ℤ) = (r : ℤ) + 3 * (g : ℤ) := by omega
      rw [hm_eq]
      nlinarith
    omega
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hrank_lt
  obtain ⟨f, hf_ker, hf_ne⟩ : ∃ f : Fin r → riemannRochSpace Dm, T f = 0 ∧ f ≠ 0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨f, hfk, hf0⟩ := hnot_inj
    exact ⟨f, LinearMap.mem_ker.mp hfk, hf0⟩
  have hTf : ∑ j : Fin r, (f j : F) * (h j) ^ r = 0 := congrArg Subtype.val hf_ker
  set w : F := ∑ j : Fin r, (f j : F) ^ r * h j
  set S : Finset (Fin r) := Finset.univ.filter fun j ↦ (f j : F) ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf_ne
    ext j
    have hj : j ∉ S := by rw [hemp]; exact Finset.notMem_empty j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have hw_eq_S : w = ∑ j ∈ S, (f j : F) ^ r * h j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
    simp [hjS, zero_pow hrpos.ne']
  have hterm_ne (j : Fin r) (hj : j ∈ S) : (f j : F) ^ r * h j ≠ 0 := by
    have hfj : (f j : F) ≠ 0 := (Finset.mem_filter.mp hj).2
    exact mul_ne_zero (pow_ne_zero r hfj) (hh j).1
  have hord_inj : ∀ j₁ ∈ S, ∀ j₂ ∈ S,
      Q.ord ((f j₁ : F) ^ r * h j₁) = Q.ord ((f j₂ : F) ^ r * h j₂) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    rw [Q.ord_mul (pow_ne_zero r h1) (hh j₁).1, Q.ord_pow (f j₁ : F) r, (hh j₁).2.1,
      Q.ord_mul (pow_ne_zero r h2) (hh j₂).1, Q.ord_pow (f j₂ : F) r, (hh j₂).2.1] at heq
    have hdvd : (r : ℤ) ∣ ((j₁.val : ℤ) - (j₂.val : ℤ)) := by
      refine ⟨Q.ord (f j₁ : F) - Q.ord (f j₂ : F), ?_⟩
      push_cast at heq
      linarith
    obtain ⟨t, ht⟩ := hdvd
    have hlt1 : (j₁.val : ℤ) < r := Nat.cast_lt.mpr j₁.isLt
    have hlt2 : (j₂.val : ℤ) < r := Nat.cast_lt.mpr j₂.isLt
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    have hj_eq : j₁.val = j₂.val := by omega
    exact Fin.ext hj_eq
  obtain ⟨j₀, hj₀S, hj₀_min⟩ :=
    Finset.exists_min_image S (fun j ↦ Q.ord ((f j : F) ^ r * h j)) hS_ne
  have hw0 : w ≠ 0 := by
    rw [hw_eq_S]
    refine Q.sum_ne_zero_of_forall_ord_lt hj₀S (hterm_ne j₀ hj₀S) fun j hjS hjne ↦ ?_
    refine lt_of_le_of_ne (hj₀_min j hjS) fun heq ↦ hjne (hord_inj j₀ hj₀S j hjS heq).symm
  have hwr_eq : w ^ r = ∑ j : Fin r, ((f j : F) ^ (r ^ 2) - (f j : F)) * (h j) ^ r := by
    have h1 : w ^ r = ∑ j : Fin r, (f j : F) ^ (r ^ 2) * (h j) ^ r := by
      dsimp only [w]
      rw [finset_sum_pow_of_add_pow hrpos hadd_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, sq]
    rw [h1, ← sub_zero (∑ j : Fin r, (f j : F) ^ (r ^ 2) * (h j) ^ r), ← hTf,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hord_P_nonneg (P : Place k F) (hPQ : P ≠ Q) : 0 ≤ P.ord w := by
    rw [← P.mem_integers_iff_ord_nonneg]
    refine Subring.sum_mem P.integers.toSubring fun j _ ↦ ?_
    have hfP : (f j : F) ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg]
      rcases eq_or_ne (f j : F) 0 with h0 | hne
      · simp [h0]
      · have := (mem_riemannRochSpace_iff_neg_le_ord hne).mp (f j).property P
        simpa [Dm, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hPQ] using this
    have hhP : h j ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr ((hh j).2.2 P hPQ)
    exact mul_mem (pow_mem hfP r) hhP
  have hord_P_pos (P : Place k F) (hPQ : P ≠ Q) (hP1 : P.degree = 1) : 1 ≤ P.ord w := by
    have hw_int : w ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (hord_P_nonneg P hPQ)
    have hwr_int : w ^ r ∈ P.integers := pow_mem hw_int r
    have hres_zero : IsLocalRing.residue P.integers ⟨w ^ r, hwr_int⟩ = 0 := by
      have hf_int (j : Fin r) : (f j : F) ∈ P.integers := by
        rw [P.mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (f j : F) 0 with h0 | hne
        · simp [h0]
        · have := (mem_riemannRochSpace_iff_neg_le_ord hne).mp (f j).property P
          simpa [Dm, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hPQ] using this
      have hh_int (j : Fin r) : h j ∈ P.integers :=
        P.mem_integers_iff_ord_nonneg.mpr ((hh j).2.2 P hPQ)
      have hsub_eq : (⟨w ^ r, hwr_int⟩ : P.integers) =
          ∑ j : Fin r,
            ((⟨(f j : F), hf_int j⟩ : P.integers) ^ (r ^ 2) - ⟨(f j : F), hf_int j⟩) *
              (⟨h j, hh_int j⟩ : P.integers) ^ r := by
        apply Subtype.ext
        push_cast
        exact hwr_eq
      rw [hsub_eq, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_mul, map_sub, map_pow]
      obtain ⟨c, hc⟩ :=
        (P.degree_eq_one_iff_algebraMap_surjective).mp hP1
          (IsLocalRing.residue P.integers ⟨(f j : F), hf_int j⟩)
      rw [← hc, ← map_pow, hcard_pow c, sub_self, zero_mul]
    have hwr_pos : 0 < P.ord (w ^ r) :=
      (P.residue_eq_zero_iff_ord_pos (pow_ne_zero r hw0)).mp hres_zero
    rw [P.ord_pow w r] at hwr_pos
    have : 0 < P.ord w := by nlinarith
    omega
  have hord_Q_ge : -((r * m + d₀ : ℕ) : ℤ) ≤ Q.ord w := by
    have hw_mem : w ∈ riemannRochSpace (((r * m + d₀ : ℕ) : ℤ) •
        AlgebraicGeometry.WeilDivisor.ofPoint Q) := by
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hdiv_eq : (r : ℤ) • Dm + Dd₀ =
          ((r * m + d₀ : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint Q := by
        simp only [Dm, Dd₀, smul_smul, ← add_smul]
        push_cast
        rfl
      rw [← hdiv_eq]
      exact mul_mem_riemannRochSpace_add (pow_mem_riemannRochSpace_zsmul (f j).property r)
          (hh_mem j)
    have h := (mem_riemannRochSpace_iff_neg_le_ord hw0).mp hw_mem Q
    simpa [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self] using h
  set D : Divisor k F := Divisor.principal hF (Units.mk0 w hw0)
  have hD_deg : Divisor.degree D = 0 := Divisor.degree_principal hF (Units.mk0 w hw0)
  set supp : Finset (Place k F) := D.support ∪ {Q}
  have hsum_supp : ∑ P ∈ supp, P.ord w * (P.degree : ℤ) = 0 := by
    have h1 : ∑ P ∈ supp, D P * (P.degree : ℤ) = Divisor.degree D := by
      rw [Divisor.degree_eq_sum_support]
      symm
      refine Finset.sum_subset Finset.subset_union_left fun P _ hPnot ↦ ?_
      have h0 : D P = 0 := Finsupp.notMem_support_iff.mp hPnot
      rw [h0, zero_mul]
    rw [hD_deg] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hcoeff : D P = P.ord w := Divisor.coeff_principal hF (Units.mk0 w hw0) P
    rw [hcoeff]
  set S₁ : Finset (Place k F) := hfin₁.toFinset
  have hQ_mem_S₁ : Q ∈ S₁ := hfin₁.mem_toFinset.mpr hQ
  have hS₁_sub : S₁.erase Q ⊆ supp.erase Q := by
    intro P hP
    rw [Finset.mem_erase] at hP ⊢
    refine ⟨hP.1, Finset.mem_union_left _ ?_⟩
    rw [AlgebraicGeometry.WeilDivisor.mem_support_iff, Divisor.coeff_principal, Units.val_mk0]
    have hP1 : P.degree = 1 := hfin₁.mem_toFinset.mp hP.2
    have := hord_P_pos P hP.1 hP1
    omega
  have hcard_erase :
      ((S₁.erase Q).card : ℤ) ≤ ∑ P ∈ supp.erase Q, P.ord w * (P.degree : ℤ) := by
    calc ((S₁.erase Q).card : ℤ)
        = ∑ _P ∈ S₁.erase Q, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ S₁.erase Q, P.ord w * (P.degree : ℤ) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          rw [Finset.mem_erase] at hP
          have hP1 : P.degree = 1 := hfin₁.mem_toFinset.mp hP.2
          rw [hP1, Nat.cast_one, mul_one]
          exact hord_P_pos P hP.1 hP1
      _ ≤ ∑ P ∈ supp.erase Q, P.ord w * (P.degree : ℤ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun P hP _ ↦ ?_
          rw [Finset.mem_erase] at hP
          exact mul_nonneg (hord_P_nonneg P hP.1) (Nat.cast_nonneg _)
  have hsplit_supp :
      Q.ord w * (Q.degree : ℤ) + ∑ P ∈ supp.erase Q, P.ord w * (P.degree : ℤ) = 0 := by
    rw [Finset.add_sum_erase supp (fun P ↦ P.ord w * (P.degree : ℤ))
      (Finset.mem_union_right _ (Finset.mem_singleton_self Q)), hsum_supp]
  rw [hQ, Nat.cast_one, mul_one] at hsplit_supp
  have hcard_S₁ : rationalPlaceCount k F = S₁.card := by
    rw [rationalPlaceCount_def, ← Set.ncard_coe_finset S₁]
    simp only [S₁, Set.Finite.coe_toFinset, Set.ncard_eq_toFinset_card _ hfin₁,
      Nat.card_coe_set_eq]
  have hcard_eq : (S₁.card : ℤ) = ((S₁.erase Q).card : ℤ) + 1 := by
    have := Finset.card_erase_add_one hQ_mem_S₁
    omega
  have hd₀_eq : d₀ + 1 = 2 * g + r := by omega
  have hfinal : (S₁.card : ℤ) ≤ ((r * m + d₀ + 1 : ℕ) : ℤ) := by omega
  rw [hcard_S₁]
  have hnat : S₁.card ≤ r * m + d₀ + 1 := Int.ofNat_le.mp hfinal
  have halg : r * m + d₀ + 1 = r ^ 2 + (3 * g + 1) * r + 2 * g := by
    calc r * m + d₀ + 1 = r * (r + 3 * g) + (d₀ + 1) := by ring
      _ = r * (r + 3 * g) + (2 * g + r) := by rw [hd₀_eq]
      _ = r ^ 2 + (3 * g + 1) * r + 2 * g := by ring
  omega

end BombieriUpperBound

/-! ### 2. Torus compactness lemma for power-sum bounds -/

section TorusCompactness

private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (t.length + 1) ↦ f ((a :: t).get i))).symm

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ S, Filter.Tendsto (u i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ S, u i m) Filter.atTop (nhds 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := hu a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hadd : Filter.Tendsto (fun m ↦ u a m + ∑ i ∈ S, u i m) Filter.atTop (nhds (0 + 0)) :=
      h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-- If the power sums of a finite multiset `R` of complex numbers satisfy
`‖∑ α ∈ R, α ^ m‖ ≤ C * r ^ m` for all sufficiently large `m`, then `‖α‖ ≤ r`
for every `α ∈ R`. -/
theorem norm_le_of_sum_pow_le (R : Multiset ℂ) {r C : ℝ} (hr : 0 < r) (m₀ : ℕ)
    (h : ∀ m : ℕ, m₀ ≤ m → ‖(R.map (· ^ m)).sum‖ ≤ C * r ^ m) :
    ∀ α ∈ R, ‖α‖ ≤ r := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨α₀, hα₀R, hα₀_gt⟩ := hnot
  set l : List ℂ := R.toList
  set n : ℕ := l.length
  set a : Fin n → ℂ := l.get
  have hR_sum (m : ℕ) : (R.map (· ^ m)).sum = ∑ i : Fin n, a i ^ m := by
    have h1 : R = Multiset.ofList l := (Multiset.coe_toList R).symm
    rw [h1, Multiset.map_coe, Multiset.sum_coe]
    exact list_map_sum_eq_fin_sum l (· ^ m)
  have hmem_l : α₀ ∈ l := Multiset.mem_toList.mpr hα₀R
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, a i = α₀ := List.mem_iff_get.mp hmem_l
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  set M : ℝ := Finset.univ.sup' hne_univ fun i : Fin n ↦ ‖a i‖
  have hM_ge (i : Fin n) : ‖a i‖ ≤ M :=
    Finset.le_sup' (fun i : Fin n ↦ ‖a i‖) (Finset.mem_univ i)
  have hM_gt : r < M := lt_of_lt_of_le hα₀_gt (hi₀ ▸ hM_ge i₀)
  have hM_pos : 0 < M := lt_trans hr hM_gt
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' hne_univ fun i : Fin n ↦ ‖a i‖
  set z : Fin n → ℂ := fun i ↦ a i / (M : ℂ)
  have hz_norm (i : Fin n) : ‖z i‖ = ‖a i‖ / M := by
    simp [z, Real.norm_of_nonneg hM_pos.le]
  have hz_le_one (i : Fin n) : ‖z i‖ ≤ 1 := by
    rw [hz_norm, div_le_one hM_pos]; exact hM_ge i
  set U : Finset (Fin n) := Finset.univ.filter fun i ↦ ‖z i‖ = 1
  have hi₁_mem : i₁ ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hz_norm, ← hi₁]
    exact div_self hM_pos.ne'
  have hU_card : 1 ≤ U.card := Finset.one_le_card.mpr ⟨i₁, hi₁_mem⟩
  have hUc_lt (i : Fin n) (hi : i ∈ Uᶜ) : ‖z i‖ < 1 := by
    have hne : ‖z i‖ ≠ 1 := by simpa [U] using hi
    exact lt_of_le_of_ne (hz_le_one i) hne
  have hratio_lt : r / M < 1 := (div_lt_one hM_pos).mpr hM_gt
  have hratio_nonneg : 0 ≤ r / M := div_nonneg hr.le hM_pos.le
  have htend_main : Filter.Tendsto (fun m : ℕ ↦ C * (r / M) ^ m) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul C
    simpa using this
  have htend_tail :
      Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ Uᶜ, ‖z i‖ ^ m) Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Uᶜ (fun i m ↦ ‖z i‖ ^ m) fun i hi ↦
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hUc_lt i hi)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_main) (1 / 4) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend_tail) (1 / 4) (by norm_num)
  set N : ℕ := max (max m₀ 1) (max N₁ N₂)
  have hN_m₀ : m₀ ≤ N := le_trans (le_max_left m₀ 1) (le_max_left _ _)
  have hN_N₁ : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_max_right _ _)
  have hN_N₂ : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_max_right _ _)
  set Kset : Set (Fin n → ℂ) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hK_compact : IsCompact Kset :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  set v : ℕ → (Fin n → ℂ) := fun k i ↦ z i ^ k
  have hv_mem (k : ℕ) : v k ∈ Kset := by
    intro i _
    simp only [Metric.mem_closedBall, dist_zero_right, v, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz_le_one i)
  obtain ⟨x, -, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hv_mem
  have h_cauchy : CauchySeq (v ∘ φ) := hφ_tend.cauchySeq
  obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp h_cauchy (1 / 2) (by norm_num)
  have hφ_add (d : ℕ) : φ K₀ + d ≤ φ (K₀ + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : φ (K₀ + d) < φ (K₀ + (d + 1)) := hφ_mono (by omega)
      omega
  set m : ℕ := φ (K₀ + N) - φ K₀
  have hm_ge_N : N ≤ m := by
    have := hφ_add N
    omega
  have hφ_eq : φ K₀ + m = φ (K₀ + N) := Nat.add_sub_of_le (by have := hφ_add N; omega)
  have hdist_lt : dist (v (φ (K₀ + N))) (v (φ K₀)) < 1 / 2 :=
    hK₀ (K₀ + N) (Nat.le_add_right K₀ N) K₀ le_rfl
  have hre_U (i : Fin n) (hi : i ∈ U) : (1 / 2 : ℝ) < (z i ^ m).re := by
    have hzi : ‖z i‖ = 1 := (Finset.mem_filter.mp hi).2
    have hnorm_lt : ‖z i ^ m - 1‖ < 1 / 2 := by
      have h1 : ‖z i ^ (φ K₀) * (z i ^ m - 1)‖ = ‖z i ^ m - 1‖ := by
        rw [norm_mul, norm_pow, hzi, one_pow, one_mul]
      have h2 : z i ^ (φ K₀) * (z i ^ m - 1) = v (φ (K₀ + N)) i - v (φ K₀) i := by
        simp only [v, mul_sub, mul_one, ← pow_add, hφ_eq]
      rw [← h1, h2, ← dist_eq_norm]
      exact lt_of_le_of_lt (dist_le_pi_dist (v (φ (K₀ + N))) (v (φ K₀)) i) hdist_lt
    have h3 : (1 - z i ^ m).re ≤ ‖1 - z i ^ m‖ := Complex.re_le_norm _
    rw [norm_sub_rev] at h3
    simp only [Complex.sub_re, Complex.one_re] at h3
    linarith
  have hsum_U_ge : (1 / 2 : ℝ) < ∑ i ∈ U, (z i ^ m).re := by
    have h1 : (U.card : ℝ) * (1 / 2) < ∑ i ∈ U, (z i ^ m).re := by
      calc (U.card : ℝ) * (1 / 2)
          = ∑ _i ∈ U, (1 / 2 : ℝ) := by simp
        _ < ∑ i ∈ U, (z i ^ m).re :=
            Finset.sum_lt_sum_of_nonempty ⟨i₁, hi₁_mem⟩ fun i hi ↦ hre_U i hi
    have h2 : (1 / 2 : ℝ) ≤ (U.card : ℝ) * (1 / 2) := by
      have : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_card
      linarith
    linarith
  have hsum_all : ‖∑ i : Fin n, z i ^ m‖ < 1 / 4 := by
    have h1 : ∑ i : Fin n, z i ^ m = (∑ i : Fin n, a i ^ m) / (M : ℂ) ^ m := by
      simp only [z, div_pow, ← Finset.sum_div]
    rw [h1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, ← hR_sum m]
    have hbd := h m (le_trans hN_m₀ hm_ge_N)
    have hdiv : ‖(R.map (· ^ m)).sum‖ / M ^ m ≤ C * (r / M) ^ m := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbd (pow_nonneg hM_pos.le m)
    have hlt := hN₁ m (le_trans hN_N₁ hm_ge_N)
    rw [Real.dist_eq, sub_zero] at hlt
    exact lt_of_le_of_lt (hdiv.trans (le_abs_self _)) hlt
  have hsum_tail : ∑ i ∈ Uᶜ, ‖z i‖ ^ m < 1 / 4 := by
    have hlt := hN₂ m (le_trans hN_N₂ hm_ge_N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) m)] at hlt
    exact hlt
  have hsum_U_le : ∑ i ∈ U, (z i ^ m).re < 1 / 2 := by
    have hsplit : (∑ i : Fin n, z i ^ m) = (∑ i ∈ U, z i ^ m) + (∑ i ∈ Uᶜ, z i ^ m) :=
      (Finset.sum_add_sum_compl U fun i ↦ z i ^ m).symm
    have hre_split : (∑ i : Fin n, z i ^ m).re =
        (∑ i ∈ U, (z i ^ m).re) + (∑ i ∈ Uᶜ, z i ^ m).re := by
      rw [hsplit, Complex.add_re, Complex.re_sum]
    have hre1 : (∑ i : Fin n, z i ^ m).re ≤ ‖∑ i : Fin n, z i ^ m‖ := Complex.re_le_norm _
    have hre2 : -(∑ i ∈ Uᶜ, z i ^ m).re ≤ ‖∑ i ∈ Uᶜ, z i ^ m‖ := by
      have := Complex.re_le_norm (-(∑ i ∈ Uᶜ, z i ^ m))
      simpa using this
    have hre3 : ‖∑ i ∈ Uᶜ, z i ^ m‖ ≤ ∑ i ∈ Uᶜ, ‖z i‖ ^ m := by
      calc ‖∑ i ∈ Uᶜ, z i ^ m‖
          ≤ ∑ i ∈ Uᶜ, ‖z i ^ m‖ := norm_sum_le _ _
        _ = ∑ i ∈ Uᶜ, ‖z i‖ ^ m := by simp [norm_pow]
    linarith
  linarith

end TorusCompactness

/-! ### 3. Cyclic Frobenius Galois group, tensor presentation, and Galois-descent counting -/

section GaloisDescentHelpers

/-- For a finite field `k` and a splitting field `L` of `X ^ (|k| ^ N) - X` over `k` (`0 < N`),
construct the Frobenius generator `φ : L ≃ₐ[k] L` and a group isomorphism
`Multiplicative (ZMod N) ≃* (L ≃ₐ[k] L)` sending `x` to `φ ^ (toAdd x).val`. -/
theorem exists_frobenius_galois_equiv
    {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Normal k L]
    {N : ℕ} (hN : 0 < N)
    (hsplit : Polynomial.IsSplittingField k L (X ^ (Nat.card k ^ N) - X)) :
    ∃ (φ : L ≃ₐ[k] L) (eL : Multiplicative (ZMod N) ≃* (L ≃ₐ[k] L)),
      (∀ a : L, φ a = a ^ Nat.card k) ∧ φ ^ N = 1 ∧
        (∀ x : Multiplicative (ZMod N), eL x = φ ^ (Multiplicative.toAdd x).val) ∧
        (∀ σ : L ≃ₐ[k] L, ∃ m : ℕ, σ = φ ^ m) := by
  classical
  have _ : Fintype k := Fintype.ofFinite k
  have _ : NeZero N := ⟨hN.ne'⟩
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨e, -, he⟩ := FiniteField.card k (ringChar k)
  have _ : CharP L (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k L).injective (ringChar k)
  have _ : ExpChar L (ringChar k) := ExpChar.prime hp
  obtain ⟨hcardL, hrankL, hpowL⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hN hsplit
  have _ : Finite L := Module.finite_of_finite k
  set q := Nat.card k
  have hq_eq : q = ringChar k ^ (e : ℕ) := by
    rw [show q = Fintype.card k from Nat.card_eq_fintype_card, he]
  have hadd_q (a b : L) : (a + b) ^ q = a ^ q + b ^ q := by
    rw [hq_eq]; exact add_pow_expChar_pow a b (ringChar k) (e : ℕ)
  let φ_hom : L →ₐ[k] L :=
    { toFun := fun a ↦ a ^ q
      map_one' := one_pow q
      map_mul' := fun a b ↦ mul_pow a b q
      map_zero' := zero_pow (by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero)
      map_add' := hadd_q
      commutes' := fun c ↦ by
        rw [← map_pow, show q = Fintype.card k from Nat.card_eq_fintype_card,
          FiniteField.pow_card] }
  let φ : L ≃ₐ[k] L :=
    AlgEquiv.ofBijective φ_hom (Finite.injective_iff_bijective.mp φ_hom.injective)
  have hφ_apply (a : L) : φ a = a ^ q := rfl
  have hφ_pow (m : ℕ) (a : L) : (φ ^ m) a = a ^ (q ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hφ_apply, ih, ← pow_mul, ← pow_succ]
  have hφN : φ ^ N = 1 := by
    ext a; rw [hφ_pow]; exact hpowL a
  have horder : orderOf φ = N := by
    have hdvd : orderOf φ ∣ N := orderOf_dvd_of_pow_eq_one hφN
    have hpos : 0 < orderOf φ := Nat.pos_of_dvd_of_pos hdvd hN
    refine le_antisymm (Nat.le_of_dvd hN hdvd) ?_
    by_contra hlt
    push Not at hlt
    set d := orderOf φ
    have hpow_d (a : L) : a ^ (q ^ d) = a := by
      have := congrArg (fun σ : L ≃ₐ[k] L ↦ σ a) (pow_orderOf_eq_one φ)
      rw [hφ_pow, AlgEquiv.one_apply] at this
      exact this
    set f : Polynomial L := X ^ (q ^ d) - X
    have hf_deg : f.natDegree = q ^ d := by
      have hq1 : 1 < q := Finite.one_lt_card
      have hqd1 : 1 < q ^ d := one_lt_pow₀ hq1 hpos.ne'
      have hltX : (X : Polynomial L).natDegree < (X ^ (q ^ d) : Polynomial L).natDegree := by
        rw [natDegree_X, natDegree_X_pow]; exact hqd1
      rw [show f = X ^ (q ^ d) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hltX,
        natDegree_X_pow]
    have hfne : f ≠ 0 := by
      intro h0; have := congrArg natDegree h0; rw [hf_deg, natDegree_zero] at this
      have : 0 < q ^ d := pow_pos Finite.card_pos d
      omega
    have _ : Fintype L := Fintype.ofFinite L
    have hsub : (Finset.univ : Finset L) ⊆ f.roots.toFinset := by
      intro a _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne]
      simp [f, hpow_d a]
    have hcard_le : Nat.card L ≤ q ^ d := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      calc (Finset.univ : Finset L).card
          ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = q ^ d := hf_deg
    have hlt_pow : q ^ d < q ^ N := Nat.pow_lt_pow_right Finite.one_lt_card hlt
    omega
  have hpow_mod (m : ℕ) : φ ^ (m % N) = φ ^ m := by
    conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hφN, one_pow, one_mul]
  let fL : Multiplicative (ZMod N) →* (L ≃ₐ[k] L) :=
    { toFun := fun x ↦ φ ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add, hpow_mod, pow_add] }
  have hfL_inj : Function.Injective fL := by
    intro x y hxy
    have hx : (Multiplicative.toAdd x).val < N := ZMod.val_lt _
    have hy : (Multiplicative.toAdd y).val < N := ZMod.val_lt _
    have hval_eq : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : φ ^ ((Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val) = 1 := by
          apply mul_left_cancel (a := φ ^ (Multiplicative.toAdd x).val)
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
          exact hxy.symm
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [horder] at hdvd
        have hpos : 0 < (Multiplicative.toAdd y).val - (Multiplicative.toAdd x).val := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have h1 : φ ^ ((Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val) = 1 := by
          apply mul_left_cancel (a := φ ^ (Multiplicative.toAdd y).val)
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]
          exact hxy
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [horder] at hdvd
        have hpos : 0 < (Multiplicative.toAdd x).val - (Multiplicative.toAdd y).val := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    exact Multiplicative.toAdd.injective (ZMod.val_injective N hval_eq)
  have _ : Algebra.IsSeparable k L := inferInstance
  have _ : IsGalois k L := ⟨⟩
  have hcard_eq : Nat.card (Multiplicative (ZMod N)) = Nat.card (L ≃ₐ[k] L) := by
    rw [IsGalois.card_aut_eq_finrank, hrankL, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfL_bij : Function.Bijective fL :=
    finite_bijective_of_injective_of_natCard_eq hfL_inj hcard_eq
  let eL : Multiplicative (ZMod N) ≃* (L ≃ₐ[k] L) := MulEquiv.ofBijective fL hfL_bij
  refine ⟨φ, eL, hφ_apply, hφN, fun _ ↦ rfl, fun σ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := eL.surjective σ
  exact ⟨(Multiplicative.toAdd x).val, rfl⟩

/-- Tensor presentation `L ⊗[k] E ≃ₐ[L] E_N` for a finite separable constant extension
`E_N = E · L` over an exact constant field `k`. -/
theorem liftEquiv_constantExtension_bijective
    {k L E E_N : Type*} [Field k] [Field L] [Field E] [Field E_N]
    [Algebra k L] [Algebra k E] [Algebra k E_N] [Algebra L E_N] [Algebra E E_N]
    [IsScalarTower k L E_N] [IsScalarTower k E E_N]
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (hex : IsIntegrallyClosedIn k E) (hcomp : constantCompositum E L E_N = ⊤) :
    Function.Bijective (AlgHom.liftEquiv k L E E_N (IsScalarTower.toAlgHom k E E_N)) := by
  let _ : FiniteDimensional E E_N := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have hrank : Module.finrank E E_N = Module.finrank k L := by
    have := finrank_constantCompositum_eq_finrank_of_isSeparable (k := k) E L E_N hex
    rwa [hcomp, IntermediateField.finrank_top'] at this
  let b := Module.finBasis k L
  let b' : Module.Basis (Fin (Module.finrank k L)) E E_N :=
    constantBasisOfFinrankEq (k := k) hcomp hrank b
  let μ := AlgHom.liftEquiv k L E E_N (IsScalarTower.toAlgHom k E E_N)
  have hμ_tmul (a : L) (x : E) : μ (a ⊗ₜ[k] x) = algebraMap L E_N a * algebraMap E E_N x := by
    simp [μ, AlgHom.liftEquiv_tmul, Algebra.smul_def]
  constructor
  · intro t₁ t₂ ht
    suffices ∀ t : L ⊗[k] E, μ t = 0 → t = 0 by
      have h0 : μ (t₁ - t₂) = 0 := by rw [map_sub, ht, sub_self]
      exact sub_eq_zero.mp (this (t₁ - t₂) h0)
    intro t ht0
    have hexpr : ∀ u : L ⊗[k] E, ∃ c : Fin (Module.finrank k L) → E,
        u = ∑ i, b i ⊗ₜ[k] c i := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a x =>
        refine ⟨fun i ↦ b.repr a i • x, ?_⟩
        conv_lhs => rw [← b.sum_repr a]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.smul_tmul]
      | add u v hu hv =>
        obtain ⟨c₁, rfl⟩ := hu
        obtain ⟨c₂, rfl⟩ := hv
        refine ⟨c₁ + c₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.tmul_add]
    obtain ⟨c, rfl⟩ := hexpr t
    rw [map_sum] at ht0
    have hcomb : ∑ i, c i • b' i = 0 := by
      rw [← ht0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hμ_tmul, constantBasisOfFinrankEq_apply, Algebra.smul_def, mul_comm]
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp b'.linearIndependent c hcomb
    simp [hc0]
  · intro y
    refine ⟨∑ i, b i ⊗ₜ[k] b'.repr y i, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← b'.sum_repr y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hμ_tmul, constantBasisOfFinrankEq_apply, Algebra.smul_def, mul_comm]

/-- Counting lemma for rational places of the descended field `Eτ = fixedField ρ.range`:
they are in bijection with degree-`1` places of `E'_N / L` fixed by the semilinear transport
of the Frobenius generator `φ`. -/
theorem rationalPlaceCount_fixedField_eq_card_fixed
    {k' L E'_N : Type*} [Field k'] [Finite k'] [Field L] [Field E'_N]
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N] [IsScalarTower k' L E'_N]
    [FiniteDimensional k' L] [Normal k' L]
    (hE'_N : IsFunctionField L E'_N) (hex_N : IsIntegrallyClosedIn L E'_N)
    (φ : L ≃ₐ[k'] L) (hφ_gen : ∀ σ : L ≃ₐ[k'] L, ∃ m : ℕ, σ = φ ^ m)
    (ρ : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
    (hρ : ∀ σ a, ρ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a)) :
    let Eτ := IntermediateField.fixedField ρ.range
    let στ := Place.equivOfRingEquiv φ.toRingEquiv (ρ φ).toRingEquiv (hρ φ)
    rationalPlaceCount k' Eτ =
      Nat.card {P_N : Place L E'_N | P_N.degree = 1 ∧ στ P_N = P_N} ∧
    (∀ [Algebra.IsIntegral Eτ E'_N], ∀ P_N : Place L E'_N, P_N.degree = 1 →
      ((P_N.restrict k' Eτ).degree = 1 ↔ στ P_N = P_N)) := by
  classical
  set Eτ := IntermediateField.fixedField ρ.range
  set στ := Place.equivOfRingEquiv φ.toRingEquiv (ρ φ).toRingEquiv (hρ φ)
  have _ : Algebra.IsSeparable k' L := inferInstance
  have _ : IsGalois k' L := ⟨⟩
  have _ : Finite (L ≃ₐ[k'] L) := inferInstance
  have _ : Finite ρ.range := Set.Finite.to_subtype (Set.finite_range ρ)
  have hcomp_τ : constantCompositum Eτ L E'_N = ⊤ :=
    GaloisDescent.constantCompositum_fixedField_eq_top hρ
  have hex_τ : IsIntegrallyClosedIn k' Eτ :=
    GaloisDescent.isIntegrallyClosedIn_fixedField hρ hex_N
  have hE'_N_k' : IsFunctionField k' E'_N := hE'_N.of_finiteDimensional
  have hEτ : IsFunctionField k' Eτ := hE'_N_k'.fixedField ρ.range
  have _ : FiniteDimensional Eτ E'_N :=
    finiteDimensional_of_constantCompositum_eq_top (k := k') hcomp_τ
  have _ : Algebra.IsIntegral Eτ E'_N := Algebra.IsIntegral.of_finite Eτ E'_N
  have _ : Algebra.IsAlgebraic Eτ E'_N := inferInstance
  have hfix_elem (x : Eτ) : (ρ φ) (x : E'_N) = (x : E'_N) :=
    (IntermediateField.mem_fixedField_iff ρ.range (x : E'_N)).mp x.property (ρ φ) ⟨φ, rfl⟩
  have hfix_symm (x : Eτ) : (ρ φ).symm (x : E'_N) = (x : E'_N) := by
    apply (ρ φ).injective; simp [hfix_elem x]
  have hrestrict_στ (P_N : Place L E'_N) :
      (στ P_N).restrict k' Eτ = P_N.restrict k' Eτ := by
    refine (Place.restrict_eq_iff_integers_le k' Eτ (στ P_N) (P_N.restrict k' Eτ)).mpr ?_
    intro x hx
    have hx' : (x : E'_N) ∈ P_N.integers :=
      (Place.mem_integers_restrict_iff k' Eτ P_N x).mp hx
    rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]
    change P_N.valuation ((ρ φ).symm (x : E'_N)) ≤ 1
    rw [hfix_symm x]
    exact P_N.mem_integers_iff.mp hx'
  have hdeg_iff : ∀ P_N : Place L E'_N, P_N.degree = 1 →
      ((P_N.restrict k' Eτ).degree = 1 ↔ στ P_N = P_N) := by
    intro P_N hP1
    constructor
    · intro hQ1
      obtain ⟨P₀, -, huniq⟩ :=
        Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
          hEτ hcomp_τ hQ1
      exact (huniq (στ P_N) (hrestrict_στ P_N)).trans (huniq P_N rfl).symm
    · intro hfixP
      have hfix_pow : ∀ m : ℕ, ∀ z : E'_N,
          P_N.valuation (((ρ φ) ^ m).symm z) = P_N.valuation z := by
        intro m
        induction m with
        | zero =>
          intro z
          have h1 : ((ρ φ) ^ 0).symm z = z := rfl
          rw [h1]
        | succ m ih =>
          intro z
          have hstep (w : E'_N) : P_N.valuation ((ρ φ).symm w) = P_N.valuation w := by
            have := congrArg (fun Q : Place L E'_N ↦ Q.valuation w) hfixP
            simpa [στ] using this
          have heq : ((ρ φ) ^ (m + 1)).symm z = ((ρ φ) ^ m).symm ((ρ φ).symm z) := by
            apply ((ρ φ) ^ (m + 1)).injective
            rw [AlgEquiv.apply_symm_apply, pow_succ', AlgEquiv.mul_apply,
              AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          rw [heq, ih, hstep]
      have hfix_all : ∀ g : E'_N ≃ₐ[Eτ] E'_N, ∀ z : E'_N,
          P_N.valuation (g.symm z) = P_N.valuation z := by
        intro g z
        have hsurj := FixedPoints.toAlgAut_surjective ρ.range E'_N
        let g' : E'_N ≃ₐ[FixedPoints.subfield ρ.range E'_N] E'_N :=
          AlgEquiv.ofCommutes g.toRingEquiv (fun ⟨x, hx⟩ ↦ g.commutes ⟨x, hx⟩)
        obtain ⟨⟨γ, σ, hγ⟩, hg'⟩ := hsurj g'
        obtain ⟨m, rfl⟩ := hφ_gen σ
        have hg_eq : ∀ w : E'_N, g w = ((ρ φ) ^ m) w := fun w ↦ by
          have hw :=
            congrArg (fun f : E'_N ≃ₐ[FixedPoints.subfield ρ.range E'_N] E'_N ↦ f w) hg'
          have hγ' : γ = (ρ φ) ^ m := by rw [← hγ, map_pow]
          simpa [g', MulSemiringAction.toAlgAut, hγ'] using hw.symm
        have hsymm_eq : g.symm z = ((ρ φ) ^ m).symm z := by
          apply g.injective
          rw [g.apply_symm_apply, hg_eq, ((ρ φ) ^ m).apply_symm_apply]
        rw [hsymm_eq]
        exact hfix_pow m z
      have h_gal : IsGalois Eτ E'_N := IsGalois.of_fixed_field E'_N ρ.range
      have hsingle : {P' : Place L E'_N | P'.restrict k' Eτ = P_N.restrict k' Eτ} = {P_N} := by
        ext P'
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hres
          let eC := Place.constantsEquiv k' L E'_N
          have hres_eC (Q : Place L E'_N) : (eC.symm Q).restrict k' Eτ = Q.restrict k' Eτ := by
            refine (Place.restrict_eq_iff_integers_le k' Eτ (eC.symm Q) (Q.restrict k' Eτ)).mpr ?_
            intro x hx
            have hx' := (Place.mem_integers_restrict_iff k' Eτ Q x).mp hx
            simpa [eC, Place.integers_constantsEquiv_symm] using hx'
          have hres' : (eC.symm P').restrict k' Eτ = (eC.symm P_N).restrict k' Eτ := by
            rw [hres_eC, hres_eC, hres]
          obtain ⟨g, hg⟩ :=
            (Place.restrict_eq_iff_exists_smul_eq (k := k') (F := Eτ)).mp hres'.symm
          have hP'eq : eC.symm P' = eC.symm P_N := by
            rw [← hg]
            apply Place.ext
            apply Valuation.ext
            intro z
            rw [Place.valuation_smul, Place.valuation_constantsEquiv_symm]
            exact hfix_all g z
          exact eC.symm.injective hP'eq
        · rintro rfl; rfl
      have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
        hEτ hex_τ hcomp_τ (P_N.restrict k' Eτ)
      rw [hsingle, finsum_mem_singleton] at hsum
      omega
  refine ⟨?_, fun {_} ↦ hdeg_iff⟩
  rw [rationalPlaceCount_def]
  let f : {P_N : Place L E'_N | P_N.degree = 1 ∧ στ P_N = P_N} →
      {Q : Place k' Eτ | Q.degree = 1} :=
    fun P ↦ ⟨P.val.restrict k' Eτ, (hdeg_iff P.val P.property.1).mpr P.property.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro ⟨P₁, h1⟩ ⟨P₂, h2⟩ heq
      apply Subtype.ext
      have hQ1 : (P₁.restrict k' Eτ).degree = 1 := (hdeg_iff P₁ h1.1).mpr h1.2
      obtain ⟨P₀, -, huniq⟩ :=
        Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
          hEτ hcomp_τ hQ1
      exact (huniq P₁ rfl).trans (huniq P₂ (congrArg Subtype.val heq).symm).symm
    · intro ⟨Q, hQ1⟩
      obtain ⟨P_N, hP_res, huniq⟩ :=
        Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
          hEτ hcomp_τ hQ1
      have hsingle : {P' : Place L E'_N | P'.restrict k' Eτ = Q} = {P_N} := by
        ext P'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ huniq P' h, fun h ↦ h ▸ hP_res⟩
      have hP1 : P_N.degree = 1 := by
        have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
          hEτ hex_τ hcomp_τ Q
        rw [hsingle, finsum_mem_singleton, hQ1] at hsum
        exact hsum
      have hfix : στ P_N = P_N := (hdeg_iff P_N hP1).mp (hP_res.symm ▸ hQ1)
      exact ⟨⟨P_N, hP1, hfix⟩, Subtype.ext hP_res⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij).symm

/-- Hurwitz ramification bound: in a finite separable extension `E' / K'` of function fields over a
finite exact constant field `k'` with `g(K') = 0` and `r ^ 2 ≤ N₁(K')`, the set `U` of rational
places of `K'` unramified in `E'` is finite with `r ^ 2 - (2g(E') + 2[E' : K']) ≤ |U|`. -/
theorem card_unramified_rationalPlaces_ge
    {k' K' E' : Type*} [Field k'] [Finite k'] [Field K'] [Field E']
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [FiniteDimensional K' E'] [Algebra.IsSeparable K' E']
    (hK' : IsFunctionField k' K') (hE' : IsFunctionField k' E')
    (hexK' : IsIntegrallyClosedIn k' K') (hexE' : IsIntegrallyClosedIn k' E')
    (hgK' : genus k' K' = 0) {r : ℕ} (hNK' : r ^ 2 ≤ rationalPlaceCount k' K') :
    let U : Set (Place k' K') :=
      {v : Place k' K' | v.degree = 1 ∧
        ∀ P' : Place k' E', P'.restrict k' K' = v → Place.ramificationIdx K' P' = 1}
    ∃ hU_fin : U.Finite,
      (r ^ 2 : ℤ) - (2 * (genus k' E' : ℤ) + 2 * (Module.finrank K' E' : ℤ)) ≤
        (hU_fin.toFinset.card : ℤ) := by
  classical
  set N : ℕ := Module.finrank K' E'
  set gE : ℕ := genus k' E'
  set U : Set (Place k' K') :=
    {v : Place k' K' | v.degree = 1 ∧
      ∀ P' : Place k' E', P'.restrict k' K' = v → Place.ramificationIdx K' P' = 1}
  have hfin_K' := finite_setOf_degree_eq_one hK'
  have hU_fin : U.Finite := hfin_K'.subset fun _ hv ↦ hv.1
  set R_ram : Set (Place k' K') :=
    {v : Place k' K' | v.degree = 1 ∧
      ∃ P' : Place k' E', P'.restrict k' K' = v ∧ 1 < Place.ramificationIdx K' P'}
  have hR_fin : R_ram.Finite := hfin_K'.subset fun _ hv ↦ hv.1
  have hR_card : (hR_fin.toFinset.card : ℤ) ≤ 2 * (gE : ℤ) + 2 * (N : ℤ) := by
    have h_choose : ∀ v ∈ hR_fin.toFinset,
        ∃ P' : Place k' E', P'.restrict k' K' = v ∧
          P' ∈ (Divisor.different k' E' hK').support := by
      intro v hv
      obtain ⟨-, P', hres, hgt⟩ := hR_fin.mem_toFinset.mp hv
      exact ⟨P', hres, Divisor.mem_support_different_of_one_lt_ramificationIdx k' E' hK' hgt⟩
    choose fP hfP_res hfP_supp using fun (v : hR_fin.toFinset) ↦ h_choose v.val v.property
    have hinj : Function.Injective fP := fun v₁ v₂ heq ↦ Subtype.ext (by
      rw [← hfP_res v₁, ← hfP_res v₂, heq])
    have hcard_le : hR_fin.toFinset.card ≤ (Divisor.different k' E' hK').support.card := by
      have := Fintype.card_le_of_injective
        (fun v : hR_fin.toFinset ↦
          (⟨fP v, hfP_supp v⟩ : (Divisor.different k' E' hK').support))
        (fun v₁ v₂ h ↦ hinj (congrArg Subtype.val h))
      simpa using this
    have hsupp_le : ((Divisor.different k' E' hK').support.card : ℤ) ≤
        Divisor.degree (Divisor.different k' E' hK') := by
      rw [Divisor.degree_eq_sum_support]
      calc ((Divisor.different k' E' hK').support.card : ℤ)
          = ∑ _P' ∈ (Divisor.different k' E' hK').support, (1 : ℤ) := by simp
        _ ≤ ∑ P' ∈ (Divisor.different k' E' hK').support,
              (Divisor.different k' E' hK') P' * (P'.degree : ℤ) := by
            refine Finset.sum_le_sum fun P' hP' ↦ ?_
            have h1 : 1 ≤ (Divisor.different k' E' hK') P' := by
              have hc : (Divisor.different k' E' hK') P' =
                  (Divisor.different k' E' hK').coeff P' := rfl
              rw [hc, Divisor.coeff_different]
              have hne := (Divisor.mem_support_different_iff k' E' hK').mp hP'
              omega
            have h2 : (1 : ℤ) ≤ (P'.degree : ℤ) :=
              Nat.cast_le.mpr (P'.one_le_degree_of_isFunctionField hE')
            nlinarith
    have hhurw := hurwitz_genus_formula (k := k') (k' := k') (F := K') (F' := E')
      hK' hE' hexK' hexE'
    simp only [Module.finrank_self, Nat.cast_one, one_mul, hgK', Nat.cast_zero] at hhurw
    have : (hR_fin.toFinset.card : ℤ) ≤ Divisor.degree (Divisor.different k' E' hK') :=
      le_trans (Int.ofNat_le.mpr hcard_le) hsupp_le
    omega
  refine ⟨hU_fin, ?_⟩
  have hdisj : Disjoint hU_fin.toFinset hR_fin.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvU hvR
    obtain ⟨-, hU'⟩ := hU_fin.mem_toFinset.mp hvU
    obtain ⟨-, P', hres, hgt⟩ := hR_fin.mem_toFinset.mp hvR
    have := hU' P' hres
    omega
  have hunion : hfin_K'.toFinset = hU_fin.toFinset ∪ hR_fin.toFinset := by
    ext v
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, U, R_ram]
    constructor
    · intro hv1
      by_cases hall : ∀ P' : Place k' E', P'.restrict k' K' = v →
          Place.ramificationIdx K' P' = 1
      · exact Or.inl ⟨hv1, hall⟩
      · push Not at hall
        obtain ⟨P', hres, hne⟩ := hall
        have hpos := Place.ramificationIdx_pos (F := K') P'
        exact Or.inr ⟨hv1, P', hres, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard_S1 : rationalPlaceCount k' K' = hfin_K'.toFinset.card := by
    rw [rationalPlaceCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_K']
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [← hunion, ← hcard_S1] at hadd
  have hNK'Z : (r : ℤ) ^ 2 ≤ (hfin_K'.toFinset.card : ℤ) := by
    rw [← hcard_S1]; exact_mod_cast hNK'
  omega

/-- Pure integer algebra finishing the Galois-twist lower bound. -/
lemma galois_twist_arith {N M gE r uCard sH sC nF : ℕ}
    (hM_pos : 0 < M) (hM_le_N : M ≤ N) (hr : 2 * gE + 1 < r)
    (hU : (r ^ 2 : ℤ) - (2 * (gE : ℤ) + 2 * (N : ℤ)) ≤ (uCard : ℤ))
    (hsplit : sH + sC = N * uCard)
    (hH_le : sH ≤ M * nF)
    (hC_le : sC ≤ (N - M) * (r ^ 2 + (3 * gE + 1) * r + 2 * gE)) :
    (r ^ 2 : ℤ) - ((N * (3 * gE + 2 * N + 3) : ℕ) : ℤ) * r ≤ (nF : ℤ) := by
  have hmain_int : (N : ℤ) * ((r ^ 2 : ℤ) - (2 * gE + 2 * N)) ≤
      (M : ℤ) * (nF : ℤ) +
        ((N : ℤ) - (M : ℤ)) * ((r ^ 2 : ℤ) + (3 * gE + 1) * r + 2 * gE) := by
    have h1 : (N : ℤ) * ((r ^ 2 : ℤ) - (2 * gE + 2 * N)) ≤ (N : ℤ) * (uCard : ℤ) :=
      mul_le_mul_of_nonneg_left hU (Int.natCast_nonneg N)
    have h2 : (N : ℤ) * (uCard : ℤ) = (sH : ℤ) + (sC : ℤ) := by exact_mod_cast hsplit.symm
    have h3 : (sH : ℤ) ≤ (M : ℤ) * (nF : ℤ) := by exact_mod_cast hH_le
    have h4 : (sC : ℤ) ≤
        ((N : ℤ) - (M : ℤ)) * ((r ^ 2 : ℤ) + (3 * gE + 1) * r + 2 * gE) := by
      have : ((N - M : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) := by omega
      rw [← this]
      exact_mod_cast hC_le
    linarith
  have hstep1 : (M : ℤ) * ((r ^ 2 : ℤ) - (nF : ℤ)) ≤
      (N : ℤ) * ((3 * (gE : ℤ) + 1) * r + 4 * gE + 2 * N) := by
    have hnonneg : (0 : ℤ) ≤ (3 * (gE : ℤ) + 1) * r + 2 * gE := by positivity
    have hNM : ((N : ℤ) - (M : ℤ)) * ((3 * (gE : ℤ) + 1) * r + 2 * gE) ≤
        (N : ℤ) * ((3 * (gE : ℤ) + 1) * r + 2 * gE) :=
      mul_le_mul_of_nonneg_right (by omega) hnonneg
    linarith
  have hstep2 : (3 * (gE : ℤ) + 1) * r + 4 * gE + 2 * N ≤
      (3 * (gE : ℤ) + 2 * N + 3) * r := by
    have hr1 : (1 : ℤ) ≤ r := by omega
    have hg_r : 2 * (gE : ℤ) < r := by omega
    nlinarith
  have hstep3 : (M : ℤ) * ((r ^ 2 : ℤ) - (nF : ℤ)) ≤
      (M : ℤ) * ((N : ℤ) * (3 * (gE : ℤ) + 2 * N + 3) * r) := by
    have hA : (N : ℤ) * ((3 * (gE : ℤ) + 1) * r + 4 * gE + 2 * N) ≤
        (N : ℤ) * ((3 * (gE : ℤ) + 2 * N + 3) * r) :=
      mul_le_mul_of_nonneg_left hstep2 (Int.natCast_nonneg N)
    have hB_nonneg : (0 : ℤ) ≤ (N : ℤ) * (3 * (gE : ℤ) + 2 * N + 3) * r := by positivity
    have hB : (N : ℤ) * (3 * (gE : ℤ) + 2 * N + 3) * r ≤
        (M : ℤ) * ((N : ℤ) * (3 * (gE : ℤ) + 2 * N + 3) * r) :=
      le_mul_of_one_le_left hB_nonneg (by omega)
    linarith
  have hfinal : (r ^ 2 : ℤ) - (nF : ℤ) ≤ (N : ℤ) * (3 * (gE : ℤ) + 2 * N + 3) * r :=
    le_of_mul_le_mul_left hstep3 (by omega : (0 : ℤ) < M)
  push_cast
  linarith

end GaloisDescentHelpers

end TauCeti
