module

public import PaperLib.Algebra.MonoidAlgebra.ClassTrace

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Torsion-Unit Partial-Augmentation Support Theorem

For a finite group `G` and a torsion unit `u ∈ (ℤ[G])ˣ` satisfying `u ^ n = 1` with `0 < n`, this
module proves Hertweck's support theorem: every element `g : G` whose order does not divide `n` has
vanishing conjugacy-class partial augmentation
`MonoidAlgebra.classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) = 0`.

## Main declarations

* `MonoidAlgebra.classTraceLinearMap_eq_zero_of_not_orderOf_dvd`: vanishing when `u ^ n = 1`
  (`0 < n`) and `¬ orderOf g ∣ n`.
* `MonoidAlgebra.classTraceLinearMap_eq_zero_of_not_orderOf_dvd_orderOf`: vanishing when `u` has
  finite order and `¬ orderOf g ∣ orderOf u`.
* `MonoidAlgebra.classTraceLinearMap_perm_fin_three_torsion_witness`: non-vacuity witness in
  `ℤ[Equiv.Perm (Fin 3)]` with a transposition of order `2` and a `3`-cycle class.

## References

* Brecht F. Verbeken, *The N-Prime Graph Question is equivalent to the Prime Graph Question*,
  arXiv:2607.29105 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MonoidAlgebra

open scoped TensorProduct

/-! ### 1. Arithmetic Factorization and Exponent Splitting -/

private theorem exists_prime_factorization_split {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hdvd : ¬ m ∣ n) :
    ∃ q a r x y : ℕ, q.Prime ∧ 1 ≤ a ∧ 0 < r ∧ Nat.Coprime q r ∧ q ^ a ∣ m ∧
      m ∣ q ^ a * r ∧ n ∣ q ^ (a - 1) * r ∧
      x * r ≡ 1 [MOD q ^ a] ∧ x * r + y * q ^ a ≡ 1 [MOD q ^ a * r] := by
  obtain ⟨q, hqnot⟩ := not_forall.mp <| Finsupp.le_def.not.mp <|
    mt (Nat.factorization_le_iff_dvd hm.ne' hn.ne').mp hdvd
  have hlt : n.factorization q < m.factorization q := lt_of_not_ge hqnot
  have hq : q.Prime := by_contra fun hnp ↦ by
    rw [Nat.factorization_eq_zero_of_not_prime m hnp] at hlt; exact Nat.not_lt_zero _ hlt
  let a := m.factorization q; let c := n.factorization q
  let b := m / q ^ a; let d := n / q ^ c; let r := Nat.lcm b d
  have hqam : q ^ a ∣ m := Nat.ordProj_dvd m q
  have hm_eq : q ^ a * b = m := Nat.mul_div_cancel' hqam
  have hn_eq : q ^ c * d = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hr_pos : 0 < r := Nat.lcm_pos
    (Nat.pos_of_ne_zero fun h ↦ hm.ne' (by rw [← hm_eq, h, mul_zero]))
    (Nat.pos_of_ne_zero fun h ↦ hn.ne' (by rw [← hn_eq, h, mul_zero]))
  have hndvd {k u : ℕ} (hk : k ≠ 0) (hu : u = k.factorization q) : ¬ q ∣ k / q ^ u := fun h ↦ by
    have hqdu : q ^ u ∣ k := hu ▸ Nat.ordProj_dvd k q
    have hle : u + 1 ≤ k.factorization q := (hq.pow_dvd_iff_le_factorization hk).mp <| by
      rw [pow_succ]
      conv_rhs => rw [← Nat.mul_div_cancel' hqdu]
      exact mul_dvd_mul_left _ h
    omega
  have hqr : Nat.Coprime q r := ((hq.coprime_iff_not_dvd.mpr (hndvd hm.ne' rfl)).mul_right
    (hq.coprime_iff_not_dvd.mpr (hndvd hn.ne' rfl))).coprime_dvd_right
    (Nat.lcm_dvd (dvd_mul_right b d) (dvd_mul_left d b))
  have hqar : Nat.Coprime (q ^ a) r := hqr.pow_left a
  have : NeZero (q ^ a) := ⟨pow_ne_zero a hq.ne_zero⟩; have : NeZero r := ⟨hr_pos.ne'⟩
  let ux := ZMod.unitOfCoprime r hqar.symm; let uy := ZMod.unitOfCoprime (q ^ a) hqar
  let x : ℕ := (ux⁻¹ : (ZMod (q ^ a))ˣ).val.val; let y : ℕ := (uy⁻¹ : (ZMod r)ˣ).val.val
  have hx : x * r ≡ 1 [MOD q ^ a] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (x : ZMod (q ^ a)) = ((ux⁻¹ : (ZMod (q ^ a))ˣ) : ZMod (q ^ a)) by simp [x],
      ← ZMod.coe_unitOfCoprime r hqar.symm, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hy : y * q ^ a ≡ 1 [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (y : ZMod r) = ((uy⁻¹ : (ZMod r)ˣ) : ZMod r) by simp [y],
      ← ZMod.coe_unitOfCoprime (q ^ a) hqar, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨q, a, r, x, y, hq, Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le c) hlt), hr_pos,
    hqr, hqam, (by rw [← hm_eq]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left b d)),
    (by
      rw [← hn_eq]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow q (Nat.le_sub_one_of_lt hlt))
        (Nat.dvd_lcm_right b d)),
    hx, (Nat.modEq_and_modEq_iff_modEq_mul hqar).mp
      ⟨by simpa using hx.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q ^ a) y)),
       by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r x)).add hy⟩⟩

/-! ### 2. Bimodule Operators and Trace Formula -/

private theorem mulLeft_pow {A G : Type*} [CommRing A] [Group G] (u : MonoidAlgebra A G) (k : ℕ) :
    (LinearMap.mulLeft A u) ^ k = LinearMap.mulLeft A (u ^ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id]
  | succ k ih =>
    exact LinearMap.ext fun _ ↦ by
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, pow_succ, mul_assoc]

private theorem mulRight_single_pow {A G : Type*} [CommRing A] [Group G] (h : G) (k : ℕ) :
    (LinearMap.mulRight A (single h (1 : A))) ^ k =
      LinearMap.mulRight A (single (h ^ k) (1 : A)) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id, ← one_def]
  | succ k ih =>
    exact LinearMap.ext fun _ ↦ by
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
        mul_assoc, single_mul_single, one_mul, pow_succ']; rfl

private theorem coeff_mul_single_one_eq {A G : Type*} [CommRing A] [Group G]
    (z : MonoidAlgebra A G) (k h : G) : (z * single k (1 : A)).coeff h = z.coeff (h * k⁻¹) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single g r =>
    classical
    rw [single_mul_single, mul_one, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, mul_inv_eq_iff_eq_mul]

private theorem trace_mulLeft_mul_mulRight {A G : Type*} [CommRing A] [Group G] [Fintype G]
    (u : MonoidAlgebra ℤ G) (g : G) :
    let uA := mapRingHom G (Int.castRingHom A) u
    LinearMap.trace A (MonoidAlgebra A G)
      (LinearMap.mulLeft A uA * LinearMap.mulRight A (single g⁻¹ (1 : A))) =
      ∑ h : G, (u.coeff (h * g * h⁻¹) : A) := by
  classical
  intro uA
  rw [LinearMap.trace_eq_matrix_trace A (MonoidAlgebra.basis G A) _, Matrix.trace]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ((LinearMap.mulLeft A uA * LinearMap.mulRight A (single g⁻¹ (1 : A)))
    (MonoidAlgebra.basis G A h)).coeff h = _
  rw [MonoidAlgebra.basis_apply]
  change (uA * (single h (1 : A) * single g⁻¹ (1 : A))).coeff h = _
  rw [single_mul_single, mul_one, coeff_mul_single_one_eq, mul_inv_rev, inv_inv, ← mul_assoc]
  simp [uA]

private theorem sum_coeff_conj_eq_card_centralizer_mul_classTrace {G : Type*} [Group G] [Fintype G]
    (u : MonoidAlgebra ℤ G) (g : G) :
    ∑ h : G, u.coeff (h * g * h⁻¹) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) *
        classTraceLinearMap ℤ G u (ConjClasses.mk g) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun h : G ↦ h * g * h⁻¹) (fun _ _ ↦ Finset.mem_univ _)
    (fun h : G ↦ u.coeff (h * g * h⁻¹))]
  have hfib : ∀ y : G, (∑ h ∈ Finset.univ with h * g * h⁻¹ = y, u.coeff (h * g * h⁻¹)) =
      if ConjClasses.mk y = ConjClasses.mk g then
        (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) * u.coeff y else 0 := fun y ↦ by
    rw [Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]]
    by_cases hy : ConjClasses.mk y = ConjClasses.mk g
    · rw [ite_eq_left hy, Finset.sum_const, nsmul_eq_mul]; congr 2
      obtain ⟨h₀, hh₀⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy).symm
      rw [← Fintype.card_coe (Finset.univ.filter (fun h : G ↦ h * g * h⁻¹ = y)),
        ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun h ↦ ⟨h₀⁻¹ * h.val, Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
            rw [Set.mem_singleton_iff.mp hz]
            have hhy := (Finset.mem_filter.mp h.property).2.trans hh₀.symm
            calc g * (h₀⁻¹ * h.val) = h₀⁻¹ * (h₀ * g * h₀⁻¹ * h.val) := by simp [mul_assoc]
              _ = (h₀⁻¹ * h.val) * g := by
                  rw [← hhy, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_assoc]⟩
          invFun := fun c ↦ ⟨h₀ * c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hc := (Subgroup.mem_centralizer_iff.mp c.property g (Set.mem_singleton g)).symm
            calc (h₀ * c.val) * g * (h₀ * c.val)⁻¹ = h₀ * (c.val * g) * c.val⁻¹ * h₀⁻¹ := by
                  simp [mul_assoc]
              _ = y := by rw [hc]; simp [mul_assoc, hh₀]⟩⟩
          left_inv := fun h ↦ Subtype.ext (mul_inv_cancel_left h₀ h.val)
          right_inv := fun c ↦ Subtype.ext (inv_mul_cancel_left h₀ c.val) }
    · rw [ite_eq_right hy]
      exact Finset.sum_eq_zero fun h hh ↦ False.elim <| hy
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, (Finset.mem_filter.mp hh).2⟩).symm)
  simp_rw [hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  congr 1; rw [classTraceLinearMap_apply]; symm
  refine Finset.sum_subset (fun x hx ↦ by simp_all) (fun x hx hnx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff,
      not_and] at hx hnx; by_contra hne; exact hnx hne hx)

/-! ### 3. Cyclotomic Domain and Local Artinian Quotients -/

private theorem not_isUnit_prime_of_adjoin_root {r q : ℕ} (hr : 0 < r) (hq : q.Prime) :
    let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    ¬ IsUnit (q : Algebra.adjoin ℤ ({ζ₀} : Set ℂ)) := by
  intro ζ₀ hunit; obtain ⟨s, hs⟩ := hunit.exists_right_inv
  have hζ₀ : IsPrimitiveRoot ζ₀ r := Complex.isPrimitiveRoot_exp r hr.ne'
  have hint : Algebra.IsIntegral ℤ (Algebra.adjoin ℤ ({ζ₀} : Set ℂ)) :=
    Algebra.IsIntegral.adjoin fun _ hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Polynomial.X ^ r - 1, Polynomial.monic_X_pow_sub_C _ hr.ne',
        by simp [hζ₀.pow_eq_one]⟩
  obtain ⟨P, hPmonic, hPval⟩ := (Subalgebra.isIntegral_iff _).mp hint s s.property
  set k := P.natDegree; have hqs : (q : ℂ) * (s : ℂ) = 1 := by simpa using congrArg Subtype.val hs
  have hsum : (s : ℂ) ^ k + ∑ i ∈ Finset.range k, (P.coeff i : ℂ) * (s : ℂ) ^ i = 0 := by
    have hae := Polynomial.aeval_eq_sum_range' (x := (s : ℂ)) (Nat.lt_succ_self k)
    rw [Polynomial.aeval_def, hPval, Finset.sum_range_succ, ← Polynomial.leadingCoeff,
      hPmonic.leadingCoeff, one_smul, add_comm] at hae; simpa [zsmul_eq_mul] using hae.symm
  have hmul := congrArg (fun z : ℂ ↦ (q : ℂ) ^ k * z) hsum
  rw [mul_zero, mul_add, ← mul_pow, hqs, one_pow, Finset.mul_sum] at hmul
  rw [Finset.sum_congr rfl fun i hi ↦ by
    calc (q : ℂ) ^ k * ((P.coeff i : ℂ) * (s : ℂ) ^ i)
        = (P.coeff i : ℂ) * (q : ℂ) ^ (k - i) * ((q : ℂ) * (s : ℂ)) ^ i := by
          conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
          rw [pow_add, mul_pow]; ring
      _ = (P.coeff i : ℂ) * (q : ℂ) ^ (k - i) := by rw [hqs, one_pow, mul_one]] at hmul
  have hint_eq : (1 : ℤ) + ∑ i ∈ Finset.range k, P.coeff i * (q : ℤ) ^ (k - i) = 0 := by
    apply Int.cast_injective (α := ℂ); push_cast; exact hmul
  have hdvd : (q : ℤ) ∣ ∑ i ∈ Finset.range k, P.coeff i * (q : ℤ) ^ (k - i) :=
    Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
  exact hq.ne_one <| Nat.dvd_one.mp <| Int.natCast_dvd_natCast.mp <| by
    rw [Nat.cast_one, eq_neg_of_add_eq_zero_left hint_eq]; exact hdvd.neg_right

private theorem isUnit_quotient_pow_of_notMem {S : Type*} [CommRing S] {𝔮 : Ideal S}
    (h𝔮 : 𝔮.IsMaximal) (N : ℕ) {s : S} (hs : s ∉ 𝔮) : IsUnit (Ideal.Quotient.mk (𝔮 ^ N) s) := by
  have hsup : 𝔮 ⊔ Ideal.span {s} = ⊤ := by_contra fun hne ↦
    hs ((h𝔮.eq_of_le hne le_sup_left) ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  obtain ⟨b, hb, _, hc, hbc⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : S) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hc
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (𝔮 ^ N) (t * ∑ i ∈ Finset.range N, b ^ i)) ?_
  rw [← map_mul, show s * (t * ∑ i ∈ Finset.range N, b ^ i) = 1 - b ^ N by
      rw [← mul_assoc, eq_sub_of_add_eq' hbc, mul_neg_geom_sum],
    map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hb N), sub_zero]

private theorem isLocalRing_quotient_pow {S : Type*} [CommRing S] {𝔮 : Ideal S}
    (h𝔮 : 𝔮.IsMaximal) {N : ℕ} (hN : 1 ≤ N) : IsLocalRing (S ⧸ 𝔮 ^ N) := by
  have : Nontrivial (S ⧸ 𝔮 ^ N) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    h𝔮.ne_top (top_unique (htop ▸ by simpa using Ideal.pow_le_pow_right hN (I := 𝔮)))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases hs : s ∈ 𝔮
  · right; rw [← map_one (Ideal.Quotient.mk (𝔮 ^ N)), ← map_sub]
    exact isUnit_quotient_pow_of_notMem h𝔮 N fun hm ↦
      h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using add_mem hm hs) isUnit_one)
  · exact Or.inl (isUnit_quotient_pow_of_notMem h𝔮 N hs)

private theorem charP_residueField_quotient_pow {S : Type*} [CommRing S] {𝔮 : Ideal S}
    (h𝔮 : 𝔮.IsMaximal) {N q : ℕ} (hN : 1 ≤ N) (hq : q.Prime) (hq_mem : (q : S) ∈ 𝔮) :
    let _ := isLocalRing_quotient_pow h𝔮 hN
    CharP (IsLocalRing.ResidueField (S ⧸ 𝔮 ^ N)) q := by
  let _ := isLocalRing_quotient_pow h𝔮 hN
  have hcomap : Ideal.comap (Ideal.Quotient.mk (𝔮 ^ N))
      (Ideal.map (Ideal.Quotient.mk (𝔮 ^ N)) 𝔮) = 𝔮 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change 𝔮 ⊔ RingHom.ker (Ideal.Quotient.mk (𝔮 ^ N)) = 𝔮
    rw [Ideal.mk_ker, sup_of_le_left (by simpa using Ideal.pow_le_pow_right hN (I := 𝔮))]
  have hmax : Ideal.map (Ideal.Quotient.mk (𝔮 ^ N)) 𝔮 = IsLocalRing.maximalIdeal (S ⧸ 𝔮 ^ N) :=
    IsLocalRing.eq_maximalIdeal <| Ideal.isMaximal_iff.mpr
      ⟨fun h1 ↦ h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _
        (by rw [← hcomap, Ideal.mem_comap, map_one]; exact h1) isUnit_one),
       fun J x _ hx hxJ ↦ by
         obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
         exact Ideal.eq_top_of_isUnit_mem J hxJ
           (isUnit_quotient_pow_of_notMem h𝔮 N fun hs ↦ hx (Ideal.mem_map_of_mem _ hs)) ▸
           Submodule.mem_top⟩
  rw [CharP.charP_iff_prime_eq_zero hq]
  have hres : IsLocalRing.residue (S ⧸ 𝔮 ^ N) (q : S ⧸ 𝔮 ^ N) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ Ideal.mem_map_of_mem _ hq_mem)
  simpa only [map_natCast] using hres

private theorem isUnit_natCast_quotient_pow_of_coprime {S : Type*} [CommRing S] {𝔮 : Ideal S}
    (h𝔮 : 𝔮.IsMaximal) (N : ℕ) {q r : ℕ} (hqr : Nat.Coprime q r) (hq_mem : (q : S) ∈ 𝔮) :
    IsUnit (r : S ⧸ 𝔮 ^ N) := by
  have hr_not : (r : S) ∉ 𝔮 := fun hr_mem ↦ by
    have hbez : (1 : ℤ) = q * Nat.gcdA q r + r * Nat.gcdB q r := by
      have hg := Nat.gcd_eq_gcd_ab q r; rw [hqr] at hg; simpa using hg
    have h1S := congrArg (Int.cast : ℤ → S) hbez; push_cast at h1S
    exact h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ (h1S ▸ add_mem
      (𝔮.mul_mem_right _ hq_mem) (𝔮.mul_mem_right _ hr_mem)) isUnit_one)
  simpa using isUnit_quotient_pow_of_notMem h𝔮 N hr_not

/-! ### 4. Eigenspace Idempotents on Modules over a Commutative Ring -/

private noncomputable def eigenProj {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) [NeZero r] (rInv ζInv : A) (Tq' : Module.End A M) (j : ZMod r) : Module.End A M :=
  rInv • ∑ i : ZMod r, ζInv ^ (i * j).val • Tq' ^ i.val

private theorem pow_zmod_val_add {E : Type*} [Monoid E] {r : ℕ} [NeZero r] {x : E}
    (hx : x ^ r = 1) (a b : ZMod r) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) r, pow_add, pow_mul, hx, one_pow, one_mul]

private theorem pow_zmod_val_mul {E : Type*} [Monoid E] {r : ℕ} {x : E}
    (hx : x ^ r = 1) (a b : ZMod r) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_mul]
  conv_rhs => rw [← Nat.div_add_mod (a.val * b.val) r, pow_add, pow_mul, hx, one_pow, one_mul]

private theorem sum_eigenProj {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) [NeZero r] (hr_pos : 0 < r) (rInv : A) (hrInv : rInv * r = 1) (ζ ζInv : A)
    (hζ_mul : ζ * ζInv = 1) (hζ : ζ ^ r = 1)
    (hsum_zero : ∀ k : ℕ, 0 < k → k < r → ∑ i ∈ Finset.range r, (ζ ^ k) ^ i = 0)
    (Tq' : Module.End A M) : ∑ j : ZMod r, eigenProj r rInv ζInv Tq' j = 1 := by
  simp only [eigenProj, ← Finset.smul_sum]; rw [Finset.sum_comm]
  have hζInv : ζInv ^ r = 1 := by
    have h := (mul_pow ζ ζInv r).symm; rwa [hζ_mul, one_pow, hζ, one_mul] at h
  have hinner : ∀ i : ZMod r, (∑ j : ZMod r, ζInv ^ (i * j).val • Tq' ^ i.val) =
      if i = 0 then (r : A) • (1 : Module.End A M) else 0 := fun i ↦ by
    rw [← Finset.sum_smul]
    by_cases hi : i = 0
    · subst hi; simp [Finset.card_univ, ZMod.card]
    · rw [ite_eq_right hi]
      have hi_pos : 0 < i.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hi (by simpa [ZMod.val_eq_zero] using h0)
      have hi_lt : i.val < r := ZMod.val_lt i
      have hterm : ∀ j : ZMod r, ζInv ^ (i * j).val = (ζ ^ (r - i.val)) ^ j.val := fun j ↦ by
        rw [pow_zmod_val_mul hζInv i j]
        calc (ζInv ^ i.val) ^ j.val
            = (ζInv ^ i.val * (ζ ^ i.val * ζ ^ (r - i.val))) ^ j.val := by
              rw [← pow_add, Nat.add_sub_cancel' hi_lt.le, hζ, mul_one]
          _ = ((ζ * ζInv) ^ i.val * ζ ^ (r - i.val)) ^ j.val := by rw [mul_pow]; ring
          _ = (ζ ^ (r - i.val)) ^ j.val := by rw [hζ_mul, one_pow, one_mul]
      simp_rw [hterm]
      have hsum_zmod : (∑ j : ZMod r, (ζ ^ (r - i.val)) ^ j.val) =
          ∑ k ∈ Finset.range r, (ζ ^ (r - i.val)) ^ k :=
        Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
          (fun _ _ _ _ h ↦ ZMod.val_injective r h) (fun k hk ↦ ⟨(k : ZMod r),
            Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩) (fun _ _ ↦ rfl)
      rw [hsum_zmod, hsum_zero (r - i.val) (Nat.sub_pos_of_lt hi_lt) (Nat.sub_lt hr_pos hi_pos),
        zero_smul]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul, hrInv, one_smul]

private theorem mul_eigenProj_right {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) [NeZero r] (rInv ζ ζInv : A) (hζ_mul : ζ * ζInv = 1) (hζ : ζ ^ r = 1)
    (Tq' : Module.End A M) (hTq' : Tq' ^ r = 1) (j : ZMod r) :
    Tq' * eigenProj r rInv ζInv Tq' j = (ζ ^ j.val) • eigenProj r rInv ζInv Tq' j := by
  rw [eigenProj, Algebra.mul_smul_comm, Finset.mul_sum]
  have hζInv : ζInv ^ r = 1 := by
    have h := (mul_pow ζ ζInv r).symm; rwa [hζ_mul, one_pow, hζ, one_mul] at h
  have hmul : ∀ i : ZMod r, Tq' * (ζInv ^ (i * j).val • Tq' ^ i.val) =
      ζ ^ j.val • (ζInv ^ ((i + 1) * j).val • Tq' ^ (i + 1).val) := fun i ↦ by
    have hpow : Tq' * Tq' ^ i.val = Tq' ^ (i + 1).val := by
      have h1 : Tq' = Tq' ^ (1 : ZMod r).val := by
        rcases eq_or_ne r 1 with rfl | hr1
        · simp [show Tq' = 1 by simpa using hTq']
        · have : Fact (1 < r) := ⟨lt_of_le_of_ne (NeZero.pos r) (Ne.symm hr1)⟩; simp [ZMod.val_one]
      conv_lhs => lhs; rw [h1]
      rw [← pow_zmod_val_add hTq' 1 i, add_comm]
    rw [Algebra.mul_smul_comm, hpow, smul_smul,
      show ζInv ^ (i * j).val = ζ ^ j.val * ζInv ^ ((i + 1) * j).val by
        rw [show (i + 1) * j = i * j + j by ring, pow_zmod_val_add hζInv (i * j) j,
          mul_left_comm, ← mul_pow, hζ_mul, one_pow, mul_one]]
  simp_rw [hmul, ← Finset.smul_sum]; rw [smul_comm rInv]; congr 2
  exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod r)) _ _ fun _ ↦ rfl

private theorem eigenProj_idem {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) [NeZero r] (rInv : A) (hrInv : rInv * r = 1) (ζ ζInv : A) (hζ_mul : ζ * ζInv = 1)
    (hζ : ζ ^ r = 1) (Tq' : Module.End A M) (hTq' : Tq' ^ r = 1) (j : ZMod r) :
    eigenProj r rInv ζInv Tq' j * eigenProj r rInv ζInv Tq' j = eigenProj r rInv ζInv Tq' j := by
  have hpow : ∀ i : ZMod r, Tq' ^ i.val * eigenProj r rInv ζInv Tq' j =
      ζ ^ (i * j).val • eigenProj r rInv ζInv Tq' j := fun i ↦ by
    have hgen : ∀ k : ℕ, Tq' ^ k * eigenProj r rInv ζInv Tq' j =
        (ζ ^ j.val) ^ k • eigenProj r rInv ζInv Tq' j := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, mul_eigenProj_right r rInv ζ ζInv hζ_mul hζ Tq' hTq' j,
          Algebra.mul_smul_comm, ih, smul_smul, pow_succ']
    rw [hgen i.val, ← pow_mul, mul_comm j.val i.val, pow_mul, ← pow_zmod_val_mul hζ i j]
  calc eigenProj r rInv ζInv Tq' j * eigenProj r rInv ζInv Tq' j
      = rInv • ∑ i : ZMod r, ζInv ^ (i * j).val • (Tq' ^ i.val * eigenProj r rInv ζInv Tq' j) := by
          rw [eigenProj, smul_mul_assoc, Finset.sum_mul]; simp_rw [smul_mul_assoc]
    _ = rInv • ∑ _i : ZMod r, eigenProj r rInv ζInv Tq' j := by
          refine congrArg (rInv • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [hpow i, smul_smul, mul_comm (ζInv ^ _), ← mul_pow, hζ_mul, one_pow, one_smul]
    _ = eigenProj r rInv ζInv Tq' j := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul A, smul_smul,
            hrInv, one_smul]

private theorem commute_eigenProj {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) [NeZero r] (rInv ζInv : A) {Tq Tq' : Module.End A M} (hcomm : Commute Tq Tq')
    (j : ZMod r) : Commute Tq (eigenProj r rInv ζInv Tq' j) :=
  Commute.smul_right
    (Commute.sum_right _ _ _ fun i _ ↦ Commute.smul_right (hcomm.pow_right i.val) _) _

/-! ### 5. Characteristic-`q` Linear Algebra and Cyclic Basis Lifting -/

private theorem ker_mulRight_sub_one_eq_range_pow {K G : Type*} [Field K] [Group G] [Finite G]
    {q : ℕ} [CharP K q] (hq : q.Prime) {h₀ : G} (hh₀ : orderOf h₀ = q) :
    let R₀ := LinearMap.mulRight K (single h₀ (1 : K))
    LinearMap.ker (R₀ - 1) = LinearMap.range ((R₀ - 1) ^ (q - 1)) := by
  classical
  have : Fact q.Prime := ⟨hq⟩; have : Fintype G := Fintype.ofFinite G
  intro R₀; let S := R₀ - 1
  have hpoly_q : ((Polynomial.X - 1 : Polynomial K) ^ q) = Polynomial.X ^ q - 1 := by
    simpa using sub_pow_char_pow (Polynomial.X : Polynomial K) 1 1
  have hS_pred : S ^ (q - 1) = ∑ i ∈ Finset.range q, R₀ ^ i := by
    have hpoly_pred : ((Polynomial.X - 1 : Polynomial K) ^ (q - 1)) =
        ∑ i ∈ Finset.range q, Polynomial.X ^ i :=
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) <| by
        calc (Polynomial.X - 1 : Polynomial K) * (Polynomial.X - 1) ^ (q - 1)
            = (Polynomial.X - 1) ^ (1 + (q - 1)) := by rw [pow_add, pow_one]
          _ = (Polynomial.X - 1) * ∑ i ∈ Finset.range q, Polynomial.X ^ i := by
            rw [Nat.add_sub_cancel' hq.one_lt.le, hpoly_q, mul_geom_sum]
    simpa [S] using congrArg (Polynomial.aeval R₀) hpoly_pred
  have hR₀_q : R₀ ^ q = 1 := by
    rw [mulRight_single_pow, ← hh₀, pow_orderOf_eq_one, ← one_def]
    exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id]
  have hSq : S ^ q = 0 := by
    have h := congrArg (Polynomial.aeval R₀) hpoly_q
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at h; rw [h, hR₀_q, sub_self]
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
      sub_eq_zero] at hx
    have hx_pow : ∀ i : ℕ, (R₀ ^ i) x = x := fun i ↦ by
      induction i with | zero => simp [Module.End.one_eq_id] | succ i ih =>
        rw [pow_succ, mul_apply_eq_comp, hx, ih]
    have hx_coeff : ∀ a : G, ∀ i : ℕ, x.coeff (a * h₀ ^ i) = x.coeff a := fun a i ↦ by
      have h1 := congrArg (fun z : MonoidAlgebra K G ↦ z.coeff (a * h₀ ^ i)) (hx_pow i)
      rw [mulRight_single_pow, LinearMap.mulRight_apply, coeff_mul_single_one_eq,
        mul_inv_cancel_right] at h1
      exact h1.symm
    let H := Subgroup.zpowers h₀; have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    refine ⟨∑ c : G ⧸ H, single c.out (x.coeff c.out), ?_⟩
    rw [hS_pred]; ext g
    have hR₀_y : ∀ i : ℕ, (R₀ ^ i) (∑ c : G ⧸ H, single c.out (x.coeff c.out)) =
        ∑ c : G ⧸ H, single (c.out * h₀ ^ i) (x.coeff c.out) := fun i ↦ by
      rw [mulRight_single_pow, LinearMap.mulRight_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [single_mul_single, mul_one]
    simp only [LinearMap.sum_apply, coeff_sum, hR₀_y, coeff_single]
    change (FunLike.evalAddMonoidHom (G →₀ K) g : (G →₀ K) →+ K)
      (∑ i ∈ Finset.range q, ∑ c : G ⧸ H, Finsupp.single (c.out * h₀ ^ i) (x.coeff c.out)) =
      x.coeff g
    rw [map_sum]; simp_rw [map_sum, FunLike.evalAddMonoidHom_apply, Finsupp.single_apply]
    let c₀ : G ⧸ H := QuotientGroup.mk g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' c₀))
    let i₀ : ℕ := (k % (q : ℤ)).toNat; have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
    have hi₀_lt : i₀ < q := by have := Int.emod_lt_of_pos k hq0; omega
    have hi₀_eq : c₀.out * h₀ ^ i₀ = g := by
      have hdiv : (q : ℤ) * (k / (q : ℤ)) + i₀ = k := by
        dsimp [i₀]; rw [Int.toNat_of_nonneg (Int.emod_nonneg k hq0.ne'), Int.mul_ediv_add_emod]
      calc c₀.out * h₀ ^ i₀ = c₀.out * ((h₀ ^ (q : ℤ)) ^ (k / (q : ℤ)) * h₀ ^ (i₀ : ℤ)) := by
            rw [zpow_natCast h₀ q, ← hh₀, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
        _ = g := by rw [← zpow_mul, ← zpow_add, hdiv, hk, mul_inv_cancel_left]
    have hunique : ∀ i ∈ Finset.range q, ∀ c : G ⧸ H,
        c.out * h₀ ^ i = g → i = i₀ ∧ c = c₀ := fun i hi c heq ↦ by
      have hc_eq : c = c₀ := by
        have hmem : c.out⁻¹ * g ∈ H := by
          rw [← heq, inv_mul_cancel_left]
          exact H.pow_mem (Subgroup.mem_zpowers h₀) i
        exact (QuotientGroup.out_eq' c).symm.trans (QuotientGroup.eq.mpr hmem)
      subst hc_eq
      exact ⟨pow_injOn_Iio_orderOf (by simpa [hh₀] using Finset.mem_range.mp hi)
        (by simpa [hh₀] using hi₀_lt) (mul_left_cancel (heq.trans hi₀_eq.symm)), rfl⟩
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single c₀]
    · rw [ite_eq_left hi₀_eq.symm, ← hi₀_eq, hx_coeff c₀.out i₀]
    · exact fun c _ hc_ne ↦ ite_eq_right fun h ↦
        hc_ne (hunique _ (Finset.mem_range.mpr hi₀_lt) c h.symm).2
    · exact fun hc0 ↦ absurd (Finset.mem_univ c₀) hc0
    · exact fun i hi hi_ne ↦ Finset.sum_eq_zero fun c _ ↦
        ite_eq_right fun heq ↦ hi_ne (hunique i hi c heq.symm).1
    · exact fun hi0 ↦ absurd (Finset.mem_range.mpr hi₀_lt) hi0
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hq.one_lt.le,
      hSq, LinearMap.zero_apply]

private theorem finrank_ker_inter_range_pow_add {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (N : Module.End K V) (k : ℕ) :
    Module.finrank K (LinearMap.range (N ^ (k + 1))) +
      Module.finrank K ↥(LinearMap.ker N ⊓ LinearMap.range (N ^ k)) =
      Module.finrank K (LinearMap.range (N ^ k)) := by
  let f : LinearMap.range (N ^ k) →ₗ[K] V := N.domRestrict (LinearMap.range (N ^ k))
  have hrf : LinearMap.range f = LinearMap.range (N ^ (k + 1)) := by
    ext x; simp only [f, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩; exact ⟨z, by rw [pow_succ', mul_apply_eq_comp]⟩
    · rintro ⟨z, rfl⟩; exact ⟨(N ^ k) z, ⟨z, rfl⟩, by rw [pow_succ', mul_apply_eq_comp]⟩
  have hkf : LinearMap.ker f ≃ₗ[K] ↥(LinearMap.ker N ⊓ LinearMap.range (N ^ k)) :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.property, x.val.property⟩⟩, invFun :=
        fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property.1⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrf, LinearEquiv.finrank_eq hkf] at hrank

private theorem finrank_range_pow_eq_sum {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (N : Module.End K V)
    {n₀ : ℕ} (hn₀ : N ^ n₀ = 0) (i : ℕ) (hi : i ≤ n₀) :
    Module.finrank K (LinearMap.range (N ^ i)) =
      ∑ j ∈ Finset.Ico i n₀, Module.finrank K ↥(LinearMap.ker N ⊓ LinearMap.range (N ^ j)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
  induction m generalizing i with
  | zero =>
    obtain rfl : i = n₀ := by omega
    rw [Finset.Ico_self, Finset.sum_empty, hn₀, LinearMap.range_zero, finrank_bot]
  | succ m ih =>
    have him : i < n₀ := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot him, add_comm, ← ih (i + 1) him (by omega)]
    exact (finrank_ker_inter_range_pow_add N i).symm

private theorem exists_cyclic_basis_of_direct_summand {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    {q a : ℕ} [CharP K q] (hq : q.Prime) (ha : 1 ≤ a) (T : Module.End K V) (hT : T ^ (q ^ a) = 1)
    (SW : Module.End K W) (hSW_ker : LinearMap.ker SW = LinearMap.range (SW ^ (q - 1)))
    (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (hπι : π ∘ₗ ι = LinearMap.id)
    (hι : ι ∘ₗ (T ^ (q ^ (a - 1)) - 1) = SW ∘ₗ ι)
    (hπ : (T ^ (q ^ (a - 1)) - 1) ∘ₗ π = π ∘ₗ SW) :
    ∃ (t : ℕ) (b : Module.Basis (Fin t × Fin (q ^ a)) K V) (w : Fin t → V),
      ∀ l i, b (l, i) = (T ^ i.val) (w l) := by
  have : Fact q.Prime := ⟨hq⟩
  let N : Module.End K V := T - 1; let s : ℕ := q ^ (a - 1); let n₀ : ℕ := q ^ a
  have hs_pos : 0 < s := pow_pos hq.pos (a - 1); have hn₀_pos : 0 < n₀ := pow_pos hq.pos a
  have hn₀_eq : n₀ = q * s := by dsimp [n₀, s]; conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hpow_N : ∀ m : ℕ, N ^ (q ^ m) = T ^ (q ^ m) - 1 := fun m ↦ by
    have hpoly := congrArg (Polynomial.aeval T) (sub_pow_char_pow (Polynomial.X : Polynomial K) 1 m)
    simpa [N] using hpoly
  have hNn₀ : N ^ n₀ = 0 := by rw [hpow_N a, hT, sub_self]
  let S : Module.End K V := N ^ s; have hS_eq : S = T ^ s - 1 := hpow_N (a - 1)
  have hSq : S ^ q = 0 := by rw [← pow_mul, mul_comm s q, ← hn₀_eq]; exact hNn₀
  have hπ_pow : ∀ k : ℕ, (S ^ k) ∘ₗ π = π ∘ₗ (SW ^ k) := fun k ↦ by
    induction k with | zero => simp [Module.End.one_eq_id] | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, hS_eq, hπ, LinearMap.comp_assoc]
  have hker_S : LinearMap.ker S = LinearMap.range (S ^ (q - 1)) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      obtain ⟨w, hw⟩ := hSW_ker ▸ show ι v ∈ LinearMap.ker SW by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← hι, LinearMap.comp_apply, ← hS_eq,
          LinearMap.mem_ker.mp hv, map_zero]
      exact ⟨π w, by rw [← LinearMap.comp_apply, hπ_pow, LinearMap.comp_apply, hw,
        ← LinearMap.comp_apply, hπι, LinearMap.id_apply]⟩
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hq.one_lt.le,
        hSq, LinearMap.zero_apply]
  have hq_range_S : q * Module.finrank K (LinearMap.range (S ^ (q - 1))) = Module.finrank K V := by
    have h0 := finrank_range_pow_eq_sum S hSq 0 (Nat.zero_le q)
    rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.Ico_zero_eq_range] at h0
    rw [h0]; symm
    calc ∑ j ∈ Finset.range q, Module.finrank K ↥(LinearMap.ker S ⊓ LinearMap.range (S ^ j))
        = ∑ _j ∈ Finset.range q, Module.finrank K (LinearMap.range (S ^ (q - 1))) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : LinearMap.range (S ^ (q - 1)) ≤ LinearMap.range (S ^ k) := by
            rintro _ ⟨v, rfl⟩
            rw [← Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
              pow_add, mul_apply_eq_comp]; exact ⟨_, rfl⟩
          rw [hker_S, inf_of_le_left hle]
      _ = q * Module.finrank K (LinearMap.range (S ^ (q - 1))) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  let d : ℕ → ℕ := fun i ↦ Module.finrank K ↥(LinearMap.ker N ⊓ LinearMap.range (N ^ i))
  have hd_anti : ∀ i j : ℕ, i ≤ j → d j ≤ d i := fun i j hij ↦
    Submodule.finrank_mono <| inf_le_inf_left _ fun _ ⟨v, hv⟩ ↦ by
      rw [← hv, ← Nat.add_sub_cancel' hij, pow_add, mul_apply_eq_comp]; exact ⟨_, rfl⟩
  have hV_sum : Module.finrank K V = ∑ j ∈ Finset.range n₀, d j := by
    have h0 := finrank_range_pow_eq_sum N hNn₀ 0 (Nat.zero_le n₀)
    rwa [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.Ico_zero_eq_range] at h0
  have hS_sum : Module.finrank K (LinearMap.range (S ^ (q - 1))) =
      ∑ j ∈ Finset.Ico ((q - 1) * s) n₀, d j := by
    rw [show S ^ (q - 1) = N ^ ((q - 1) * s) from by dsimp [S]; rw [← pow_mul, mul_comm]]
    exact finrank_range_pow_eq_sum N hNn₀ _ (hn₀_eq ▸ Nat.mul_le_mul_right s (Nat.sub_le q 1))
  have hsplit : ∀ b : ℕ, ∑ j ∈ Finset.range (b * s), d j =
      ∑ u ∈ Finset.range b, ∑ t ∈ Finset.range s, d (u * s + t) := fun b ↦ by
    induction b with | zero => simp | succ b ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hsum_eq : ∑ _b ∈ Finset.range q, ∑ t ∈ Finset.range s, d ((q - 1) * s + t) =
      ∑ b ∈ Finset.range q, ∑ t ∈ Finset.range s, d (b * s + t) := by
    have hIco : ∑ j ∈ Finset.Ico ((q - 1) * s) n₀, d j =
        ∑ t ∈ Finset.range s, d ((q - 1) * s + t) := by
      have hn₀_sub : n₀ = (q - 1) * s + s := by
        rw [hn₀_eq]; nth_rw 1 [← Nat.sub_add_cancel hq.one_lt.le]; rw [Nat.add_mul, one_mul]
      rw [hn₀_sub, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_add (f := d) 0 s ((q - 1) * s),
        zero_add, add_comm s]
    calc ∑ _b ∈ Finset.range q, ∑ t ∈ Finset.range s, d ((q - 1) * s + t)
        = q * Module.finrank K (LinearMap.range (S ^ (q - 1))) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hS_sum, hIco]
      _ = ∑ b ∈ Finset.range q, ∑ t ∈ Finset.range s, d (b * s + t) := by
          rw [hq_range_S, hV_sum, hn₀_eq, hsplit q]
  have heach_bt : ∀ b ∈ Finset.range q, ∀ t ∈ Finset.range s,
      d ((q - 1) * s + t) = d (b * s + t) := fun b hb t ht ↦ by
    have hle : ∀ b ∈ Finset.range q, ∀ x ∈ Finset.range s, d ((q - 1) * s + x) ≤ d (b * s + x) :=
      fun b hb x _ ↦ hd_anti _ _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt (Finset.mem_range.mp hb))) x)
    exact (Finset.sum_eq_sum_iff_of_le (hle b hb)).mp
      ((Finset.sum_eq_sum_iff_of_le fun b hb ↦ Finset.sum_le_sum (hle b hb)).mp hsum_eq b hb) t ht
  have hd_const : ∀ j < n₀, d j = d 0 := fun j hj ↦ by
    have hj_div : j / s < q := Nat.div_lt_of_lt_mul (mul_comm s q ▸ hn₀_eq ▸ hj)
    have hj_mod : j % s < s := Nat.mod_lt j hs_pos
    have hd0_last : d ((q - 1) * s) = d 0 := by
      simpa using heach_bt 0 (Finset.mem_range.mpr hq.pos) 0 (Finset.mem_range.mpr hs_pos)
    have h1 : j % s ≤ (q - 1) * s :=
      hj_mod.le.trans (Nat.le_mul_of_pos_left s (Nat.sub_pos_of_lt hq.one_lt))
    rw [show j = (j / s) * s + j % s from by rw [mul_comm]; exact (Nat.div_add_mod j s).symm,
      ← heach_bt _ (Finset.mem_range.mpr hj_div) _ (Finset.mem_range.mpr hj_mod),
      heach_bt 0 (Finset.mem_range.mpr hq.pos) _ (Finset.mem_range.mpr hj_mod), zero_mul, zero_add]
    exact le_antisymm (hd_anti 0 _ (Nat.zero_le _)) (hd0_last ▸ hd_anti _ _ h1)
  have hV_mul : Module.finrank K V = n₀ * d 0 := by
    rw [hV_sum, Finset.sum_congr rfl fun j hj ↦ hd_const j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  let t₀ : ℕ := Module.finrank K (V ⧸ LinearMap.range N)
  have ht₀_eq : t₀ = d 0 := by
    have hq_rk := Submodule.finrank_quotient_add_finrank (LinearMap.range N)
    have hrk := LinearMap.finrank_range_add_finrank_ker N
    have hd0 : d 0 = Module.finrank K (LinearMap.ker N) := by
      dsimp [d]; rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, inf_top_eq]
    omega
  let bbar : Module.Basis (Fin t₀) K (V ⧸ LinearMap.range N) := Module.finBasis K _
  choose w hw using fun l : Fin t₀ ↦ Submodule.mkQ_surjective (LinearMap.range N) (bbar l)
  let B : Fin t₀ × Fin n₀ → V := fun p ↦ (T ^ p.2.val) (w p.1)
  let Sspan := Submodule.span K (Set.range B)
  have hT_inv : ∀ v ∈ Sspan, T v ∈ Sspan := fun v hv ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨⟨l, i⟩, rfl⟩; change T ((T ^ i.val) (w l)) ∈ Sspan
    rw [← mul_apply_eq_comp, ← pow_succ']
    by_cases hi : i.val + 1 < n₀
    · exact Submodule.subset_span ⟨⟨l, ⟨i.val + 1, hi⟩⟩, rfl⟩
    · rw [show i.val + 1 = n₀ by omega, hT, Module.End.one_eq_id, LinearMap.id_apply]
      exact Submodule.subset_span ⟨⟨l, ⟨0, hn₀_pos⟩⟩, rfl⟩
  have hN_pow_mem : ∀ k : ℕ, ∀ l : Fin t₀, (N ^ k) (w l) ∈ Sspan := fun k l ↦ by
    induction k with
    | zero => exact Submodule.subset_span ⟨⟨l, ⟨0, hn₀_pos⟩⟩, rfl⟩
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]; change (T - 1) ((N ^ k) (w l)) ∈ Sspan
      rw [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply]
      exact sub_mem (hT_inv _ ih) ih
  have hsup_top : ∀ k : ℕ, Sspan ⊔ LinearMap.range (N ^ k) = ⊤ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, sup_top_eq]
    | succ k ih =>
      rw [eq_top_iff]; intro x _
      obtain ⟨p, hp, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (ih ▸ Submodule.mem_top : x ∈ _)
      let coords := bbar.repr ((LinearMap.range N).mkQ y)
      have hy_mod : (LinearMap.range N).mkQ (y - ∑ l : Fin t₀, coords l • w l) = 0 := by
        rw [map_sub, map_sum]; simp_rw [map_smul, hw]; dsimp [coords]; rw [bbar.sum_repr, sub_self]
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (Submodule.ker_mkQ (LinearMap.range N) ▸
        LinearMap.mem_ker.mpr hy_mod)
      rw [eq_add_of_sub_eq' hz.symm, map_add, map_sum]; simp_rw [map_smul]; rw [← add_assoc]
      exact Submodule.add_mem_sup
        (add_mem hp (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hN_pow_mem k l)))
        ⟨z, by rw [pow_succ, mul_apply_eq_comp]⟩
  have hSspan_top : Sspan = ⊤ := by
    have h := hsup_top n₀; rwa [hNn₀, LinearMap.range_zero, sup_bot_eq] at h
  have hcard : Fintype.card (Fin t₀ × Fin n₀) = Module.finrank K V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, hV_mul, ht₀_eq]
  exact ⟨t₀, basisOfTopLeSpanOfCardEqFinrank B hSspan_top.ge hcard, w,
    fun l i ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank B hSspan_top.ge hcard) (l, i)⟩

/-! ### 6. Trace Vanishing on Eigenspaces and Main Support Theorems -/

private theorem trace_mul_eigenProj_eq_zero {A G : Type*} [CommRing A] [IsLocalRing A]
    [Group G] [Finite G] {q a r : ℕ} [NeZero r] (hq : q.Prime) (ha : 1 ≤ a)
    (hrInv ζInv : A) (Tq Tq' : Module.End A (MonoidAlgebra A G))
    (hcomm : Commute Tq Tq') (hTq : Tq ^ (q ^ a) = 1)
    {h₀ : G} (hh₀ : orderOf h₀ = q)
    (hTqs : Tq ^ (q ^ (a - 1)) = LinearMap.mulRight A (single h₀ (1 : A))) (j : ZMod r)
    (hfj_idem : eigenProj r hrInv ζInv Tq' j * eigenProj r hrInv ζInv Tq' j =
      eigenProj r hrInv ζInv Tq' j)
    [CharP (IsLocalRing.ResidueField A) q] :
    LinearMap.trace A (MonoidAlgebra A G) (Tq * eigenProj r hrInv ζInv Tq' j) = 0 := by
  have : Fintype G := Fintype.ofFinite G
  let W := MonoidAlgebra A G; let fj := eigenProj r hrInv ζInv Tq' j
  let Mj := LinearMap.range fj; let Kj := LinearMap.ker fj
  have hfjx : ∀ x : W, fj (fj x) = fj x := fun x ↦ by rw [← mul_apply_eq_comp, hfj_idem]
  have hTq_comm : Commute Tq fj := commute_eigenProj r hrInv ζInv hcomm j
  have hTq_mem : ∀ x ∈ Mj, Tq x ∈ Mj := by
    rintro _ ⟨y, rfl⟩; exact ⟨Tq y, by rw [← mul_apply_eq_comp, ← hTq_comm.eq, mul_apply_eq_comp]⟩
  let Tq_Mj : Module.End A Mj := Tq.restrict hTq_mem
  have : Module.Finite A W := Module.Finite.of_basis (MonoidAlgebra.basis G A)
  have : Module.Projective A Mj := .of_split Mj.subtype fj.rangeRestrict
    (LinearMap.ext fun ⟨_, y, rfl⟩ ↦ Subtype.ext (hfjx y))
  have : Module.Finite A Mj := .of_surjective fj.rangeRestrict fj.surjective_rangeRestrict
  have : Module.Free A Mj := Module.free_of_flat_of_isLocalRing
  let gK : W →ₗ[A] Kj := (1 - fj).codRestrict Kj fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
      map_sub, hfjx, sub_self]
  have hgK_id : ∀ x : Kj, gK (Kj.subtype x) = x := fun ⟨x, hx⟩ ↦
    Subtype.ext (by simp [gK, Module.End.one_eq_id, LinearMap.mem_ker.mp hx])
  have : Module.Projective A Kj := .of_split Kj.subtype gK (LinearMap.ext hgK_id)
  have : Module.Finite A Kj := .of_surjective gK fun x ↦ ⟨x.val, hgK_id x⟩
  have : Module.Free A Kj := Module.free_of_flat_of_isLocalRing
  let e : W ≃ₗ[A] Mj × Kj :=
    LinearEquiv.ofLinearMap (fj.rangeRestrict.prod gK) (Mj.subtype.coprod Kj.subtype)
      (LinearMap.ext fun ⟨⟨_, y₀, rfl⟩, ⟨z, hz⟩⟩ ↦ Prod.ext
        (Subtype.ext <| by simp [hfjx y₀, LinearMap.mem_ker.mp hz])
        (Subtype.ext <| by simp [gK, Module.End.one_eq_id, hfjx y₀, LinearMap.mem_ker.mp hz]))
      (LinearMap.ext fun x ↦ by simp [gK, Module.End.one_eq_id])
  have hconj : e.conj (Tq * fj) = Tq_Mj.prodMap 0 := by
    have hTy (y₀ : W) : fj (Tq (fj y₀)) = Tq (fj y₀) := by
      obtain ⟨u, hu⟩ := hTq_mem (fj y₀) ⟨y₀, rfl⟩; rw [← hu, hfjx u]
    refine LinearMap.ext fun ⟨⟨_, y₀, rfl⟩, ⟨z, hz⟩⟩ ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [LinearEquiv.conj_apply, e, hfjx y₀, LinearMap.mem_ker.mp hz, Tq_Mj, hTy]
    · simp [LinearEquiv.conj_apply, e, gK, hfjx y₀, LinearMap.mem_ker.mp hz, Tq_Mj, hTy,
        Module.End.one_eq_id]
  rw [← LinearMap.trace_conj' (Tq * fj) e, hconj, LinearMap.trace_prodMap', map_zero, add_zero]
  let K := IsLocalRing.ResidueField A; let WK := MonoidAlgebra K G
  have : Module.Finite K (K ⊗[A] Mj) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis A Mj).baseChange K)
  let RK : Module.End K WK := LinearMap.mulRight K (single h₀ (1 : K)); let SW := RK - 1
  let bA := MonoidAlgebra.basis G A; let bK := MonoidAlgebra.basis G K
  let eW : (K ⊗[A] W) ≃ₗ[K] WK := (bA.baseChange K).equiv bK (Equiv.refl G)
  let ι : (K ⊗[A] Mj) →ₗ[K] WK := eW.toLinearMap ∘ₗ Mj.subtype.baseChange K
  let π : WK →ₗ[K] (K ⊗[A] Mj) := fj.rangeRestrict.baseChange K ∘ₗ eW.symm.toLinearMap
  have hπι : π ∘ₗ ι = LinearMap.id :=
    LinearMap.restrictScalars_injective A <| TensorProduct.ext' fun k ⟨_, y, rfl⟩ ↦ by
      change π (ι (k ⊗ₜ[A] ⟨fj y, y, rfl⟩)) = k ⊗ₜ[A] ⟨fj y, y, rfl⟩
      simp only [ι, π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
        Submodule.coe_subtype, eW.symm_apply_apply]; congr 2; exact Subtype.ext (hfjx y)
  have hTq_Mj_pow : ∀ k : ℕ, ∀ x : Mj, ((Tq_Mj ^ k) x : W) = (Tq ^ k) (x : W) := fun k x ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg Tq ih
  have hTq_Mj_n₀ : Tq_Mj ^ (q ^ a) = 1 := by
    ext x; rw [hTq_Mj_pow (q ^ a) x, hTq, Module.End.one_eq_id, LinearMap.id_apply]; rfl
  let TK : Module.End K (K ⊗[A] Mj) := Tq_Mj.baseChange K
  have hTK_pow : ∀ k : ℕ, TK ^ k = (Tq_Mj ^ k).baseChange K := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.baseChange_comp]
  have hTK_n₀ : TK ^ (q ^ a) = 1 := by
    rw [hTK_pow (q ^ a), hTq_Mj_n₀]; exact LinearMap.baseChange_id
  have heW_R : eW.toLinearMap ∘ₗ ((Tq ^ (q ^ (a - 1))).baseChange K) = RK ∘ₗ eW.toLinearMap := by
    refine (bA.baseChange K).ext fun g ↦ ?_
    simp only [LinearMap.comp_apply, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_toLinearMap]
    have h1 : (Tq ^ q ^ (a - 1)) (bA g) = bA (g * h₀) := by
      dsimp only [bA]
      rw [hTqs, MonoidAlgebra.basis_apply, LinearMap.mulRight_apply, single_mul_single, mul_one,
        ← MonoidAlgebra.basis_apply]
    rw [h1, ← Module.Basis.baseChange_apply, Module.Basis.equiv_apply, Equiv.refl_apply,
      ← Module.Basis.baseChange_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
    dsimp only [RK, bK]
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, LinearMap.mulRight_apply,
      single_mul_single, mul_one]
  have heW_symm_R :
      ((Tq ^ (q ^ (a - 1))).baseChange K) ∘ₗ eW.symm.toLinearMap = eW.symm.toLinearMap ∘ₗ RK := by
    refine bK.ext fun g ↦ eW.injective ?_
    simpa [LinearEquiv.coe_toLinearMap] using congrArg (fun f ↦ f (eW.symm (bK g))) heW_R
  have hι_R : ι ∘ₗ (TK ^ (q ^ (a - 1)) - 1) = SW ∘ₗ ι := by
    simp only [ι, SW, LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp, hTK_pow]; congr 1
    rw [LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
      show Mj.subtype ∘ₗ (Tq_Mj ^ (q ^ (a - 1))) = (Tq ^ (q ^ (a - 1))) ∘ₗ Mj.subtype from
        LinearMap.ext fun x ↦ hTq_Mj_pow (q ^ (a - 1)) x,
      LinearMap.baseChange_comp, ← LinearMap.comp_assoc, heW_R, LinearMap.comp_assoc]
  have hπ_R : (TK ^ (q ^ (a - 1)) - 1) ∘ₗ π = π ∘ₗ SW := by
    simp only [π, SW, LinearMap.sub_comp, LinearMap.comp_sub, Module.End.one_eq_id,
      LinearMap.id_comp, LinearMap.comp_id, hTK_pow]; congr 1
    rw [← LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
      show (Tq_Mj ^ (q ^ (a - 1))) ∘ₗ fj.rangeRestrict =
          fj.rangeRestrict ∘ₗ (Tq ^ (q ^ (a - 1))) from
        LinearMap.ext fun x ↦ Subtype.ext <| by
          change ((Tq_Mj ^ (q ^ (a - 1))) (fj.rangeRestrict x) : W) =
            fj ((Tq ^ (q ^ (a - 1))) x)
          rw [hTq_Mj_pow, ← mul_apply_eq_comp, ← (hTq_comm.pow_left (q ^ (a - 1))).eq,
            mul_apply_eq_comp]; rfl,
      LinearMap.baseChange_comp, LinearMap.comp_assoc, heW_symm_R, ← LinearMap.comp_assoc]
  obtain ⟨t₀, bk, wk, hbk⟩ := exists_cyclic_basis_of_direct_summand hq ha TK hTK_n₀ SW
    (ker_mulRight_sub_one_eq_range_pow hq hh₀) ι π hπι hι_R hπ_R
  choose w hw using fun l : Fin t₀ ↦
    TensorProduct.mk_surjective A Mj K Ideal.Quotient.mk_surjective (wk l)
  let v : Fin t₀ × Fin (q ^ a) → Mj := fun p ↦ (Tq_Mj ^ p.2.val) (w p.1)
  have hv_tmul : ((TensorProduct.mk A K Mj) 1) ∘ v = bk := by
    ext ⟨l, i⟩; change (1 : K) ⊗ₜ[A] ((Tq_Mj ^ i.val) (w l)) = bk (l, i)
    rw [← LinearMap.baseChange_tmul,
      show (1 : K) ⊗ₜ[A] w l = (TensorProduct.mk A K Mj 1) (w l) from rfl, hw l,
      ← hTK_pow i.val, ← hbk l i]
  have hbij_A : Function.Bijective (Finsupp.linearCombination A v) :=
    Module.IsLocalRing.linearCombination_bijective_of_flat v <| hv_tmul ▸ by
      have heq : Finsupp.linearCombination K (bk : _ → K ⊗[A] Mj) = bk.repr.symm :=
        LinearMap.ext fun c ↦ (bk.repr_symm_apply c).symm
      rw [heq]; exact bk.repr.symm.bijective
  let bMj : Module.Basis (Fin t₀ × Fin (q ^ a)) A Mj :=
    Module.Basis.ofRepr (LinearEquiv.ofBijective (Finsupp.linearCombination A v) hbij_A).symm
  have hbMj : ∀ p, bMj p = v p := fun p ↦ by
    change (LinearEquiv.ofBijective (Finsupp.linearCombination A v) hbij_A)
      (Finsupp.single p 1) = v p; simp [Finsupp.linearCombination_single]
  have hn₀_pos : 0 < q ^ a := pow_pos hq.pos a
  rw [LinearMap.trace_eq_matrix_trace A bMj Tq_Mj, Matrix.trace]
  refine Finset.sum_eq_zero fun ⟨l, i⟩ _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbMj (l, i)]
  let i' : Fin (q ^ a) := ⟨(i.val + 1) % q ^ a, Nat.mod_lt _ hn₀_pos⟩
  have hshift : Tq_Mj (v (l, i)) = bMj (l, i') := by
    rw [hbMj (l, i')]; dsimp [v]; rw [← mul_apply_eq_comp, ← pow_succ']
    by_cases hi : i.val + 1 < q ^ a
    · rw [show i'.val = i.val + 1 from Nat.mod_eq_of_lt hi]
    · have hi_eq : i.val + 1 = q ^ a := by omega
      rw [hi_eq, show i'.val = 0 by simp [i', hi_eq], hTq_Mj_n₀, pow_zero,
        Module.End.one_eq_id, LinearMap.id_apply]
  have hne : (l, i') ≠ (l, i) := fun h ↦ by
    have hn₀_gt : 1 < q ^ a := one_lt_pow₀ hq.one_lt (Nat.pos_iff_ne_zero.mp ha)
    have hi_eq := congrArg (fun p : Fin t₀ × Fin (q ^ a) ↦ p.2.val) h; dsimp [i'] at hi_eq
    by_cases hi1 : i.val + 1 < q ^ a
    · rw [Nat.mod_eq_of_lt hi1] at hi_eq; omega
    · rw [show i.val + 1 = q ^ a by omega, Nat.mod_self] at hi_eq; omega
  rw [hshift, bMj.repr_self, Finsupp.single_eq_of_ne hne.symm]

private theorem trace_mulLeft_mulRight_eq_zero_of_local {A G : Type*} [CommRing A]
    [IsLocalRing A] [Group G] [Finite G] {q a r n x y : ℕ} [NeZero r]
    [CharP (IsLocalRing.ResidueField A) q] (hq : q.Prime) (ha : 1 ≤ a) (hr_pos : 0 < r)
    {g : G} (hmr : orderOf g ∣ q ^ a * r) (hnr : n ∣ q ^ (a - 1) * r)
    (hxy : x * r + y * q ^ a ≡ 1 [MOD q ^ a * r]) (rInv : A) (hrInv : rInv * (r : A) = 1)
    (ζ ζInv : A) (hζ_mul : ζ * ζInv = 1) (hζ_pow : ζ ^ r = 1)
    (hsum_zero : ∀ k : ℕ, 0 < k → k < r → ∑ i ∈ Finset.range r, (ζ ^ k) ^ i = 0)
    {uA : MonoidAlgebra A G} (huA_n : uA ^ n = 1) {h₀ : G} (hh₀ : orderOf h₀ = q)
    (hh₀_eq : h₀ = g⁻¹ ^ (x * r * q ^ (a - 1))) :
    LinearMap.trace A (MonoidAlgebra A G)
      (LinearMap.mulLeft A uA * LinearMap.mulRight A (single g⁻¹ (1 : A))) = 0 := by
  let L_u : Module.End A (MonoidAlgebra A G) := LinearMap.mulLeft A uA
  let R_ginv : Module.End A (MonoidAlgebra A G) := LinearMap.mulRight A (single g⁻¹ (1 : A))
  have hLR_comm : Commute L_u R_ginv :=
    LinearMap.ext fun w ↦ by simp [L_u, R_ginv, mul_apply_eq_comp, mul_assoc]
  have hLn : L_u ^ n = 1 := by
    rw [mulLeft_pow, huA_n]; exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id]
  have hRm : R_ginv ^ orderOf g = 1 := by
    rw [mulRight_single_pow, ← orderOf_inv, pow_orderOf_eq_one, ← one_def]
    exact LinearMap.ext fun _ ↦ by simp [Module.End.one_eq_id]
  let T : Module.End A (MonoidAlgebra A G) := L_u * R_ginv
  have hT_pow : ∀ k : ℕ, T ^ k = L_u ^ k * R_ginv ^ k := fun k ↦ hLR_comm.mul_pow k
  have hTqar : T ^ (q ^ a * r) = 1 := by
    rw [hT_pow]
    obtain ⟨_, htL⟩ := dvd_trans hnr (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow q (Nat.sub_le a 1)) r)
    obtain ⟨_, htR⟩ := hmr
    nth_rw 1 [htL]; rw [pow_mul, hLn, one_pow, htR, pow_mul, hRm, one_pow, mul_one]
  let Tq : Module.End A (MonoidAlgebra A G) := T ^ (x * r)
  let Tq' : Module.End A (MonoidAlgebra A G) := T ^ (y * q ^ a)
  have hTq_Tq' : Tq * Tq' = T := by
    dsimp [Tq, Tq']; rw [← pow_add]
    have hmod : ∀ k : ℕ, T ^ (k % (q ^ a * r)) = T ^ k := fun k ↦ by
      conv_rhs => rw [← Nat.div_add_mod k (q ^ a * r), pow_add, pow_mul, hTqar, one_pow, one_mul]
    have h1 : 1 < q ^ a := one_lt_pow₀ hq.one_lt (Nat.pos_iff_ne_zero.mp ha)
    have hgt1 : 1 < q ^ a * r := by nlinarith
    rw [← hmod (x * r + y * q ^ a), hxy, Nat.mod_eq_of_lt hgt1, pow_one]
  have hTq_pow : Tq ^ (q ^ a) = 1 := by
    dsimp [Tq]
    rw [← pow_mul, show x * r * q ^ a = (q ^ a * r) * x by ring, pow_mul, hTqar, one_pow]
  have hTq'_pow : Tq' ^ r = 1 := by
    dsimp [Tq']
    rw [← pow_mul, show y * q ^ a * r = (q ^ a * r) * y by ring, pow_mul, hTqar, one_pow]
  have hTqs : Tq ^ (q ^ (a - 1)) = LinearMap.mulRight A (single h₀ (1 : A)) := by
    dsimp [Tq]; rw [← pow_mul, hT_pow, mulRight_single_pow, ← hh₀_eq]
    obtain ⟨_, ht⟩ := dvd_trans hnr (show q ^ (a - 1) * r ∣ x * r * q ^ (a - 1) from ⟨x, by ring⟩)
    rw [ht, pow_mul, hLn, one_pow, one_mul]
  have hT_decomp : T = ∑ j : ZMod r, (ζ ^ j.val) • (Tq * eigenProj r rInv ζInv Tq' j) := by
    calc T = (Tq * Tq') * ∑ j : ZMod r, eigenProj r rInv ζInv Tq' j := by
          rw [hTq_Tq',
            sum_eigenProj r hr_pos rInv hrInv ζ ζInv hζ_mul hζ_pow hsum_zero Tq', mul_one]
      _ = ∑ j : ZMod r, Tq * (Tq' * eigenProj r rInv ζInv Tq' j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ j : ZMod r, (ζ ^ j.val) • (Tq * eigenProj r rInv ζInv Tq' j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_eigenProj_right r rInv ζ ζInv hζ_mul hζ_pow Tq' hTq'_pow j, Algebra.mul_smul_comm]
  change LinearMap.trace A (MonoidAlgebra A G) T = 0
  rw [hT_decomp, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, trace_mul_eigenProj_eq_zero hq ha rInv ζInv Tq Tq'
    (Commute.pow_pow rfl _ _) hTq_pow hh₀ hTqs j
    (eigenProj_idem r rInv hrInv ζ ζInv hζ_mul hζ_pow Tq' hTq'_pow j), mul_zero]

/-- **Torsion-unit partial-augmentation support theorem (Hertweck's support theorem)**: if `G` is a
finite group, `u : (MonoidAlgebra ℤ G)ˣ` satisfies `u ^ n = 1` for some `0 < n`, and `g : G` has
order not dividing `n`, then
`classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) = 0`. -/
theorem classTraceLinearMap_eq_zero_of_not_orderOf_dvd {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} {n : ℕ} (hn : 0 < n) (hun : u ^ n = 1) {g : G}
    (hdvd : ¬ orderOf g ∣ n) :
    classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨q, a, r, x, y, hq, ha, hr_pos, hqr, hqam, hmr, hnr, hx, hxy⟩ :=
    exists_prime_factorization_split (orderOf_pos g) hn hdvd
  have : Fact q.Prime := ⟨hq⟩
  let h₀ : G := g⁻¹ ^ (x * r * q ^ (a - 1))
  have hh₀ : orderOf h₀ = q := by
    refine orderOf_eq_prime ?_ ?_
    · have hexp : x * r * q ^ (a - 1) * q = x * (q ^ a * r) := by
        rw [mul_assoc (x * r), ← pow_succ, Nat.sub_add_cancel ha]; ring
      dsimp [h₀]; rw [← pow_mul, hexp, mul_comm x _, pow_mul]
      obtain ⟨t, ht⟩ := hmr; rw [← orderOf_inv] at ht
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow, one_pow]
    · intro h1
      have hqa_dvd : q ^ a ∣ x * r * q ^ (a - 1) :=
        dvd_trans hqam (by rw [← orderOf_inv]; exact orderOf_dvd_of_pow_eq_one h1)
      have hq_dvd_xr : q ∣ x * r := by
        rw [show q ^ a = q ^ (a - 1) * q from by rw [← pow_succ, Nat.sub_add_cancel ha],
          mul_comm (x * r)] at hqa_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos (a - 1)) hqa_dvd
      have hmod1 : x * r ≡ 1 [MOD q] := hx.of_dvd (dvd_pow_self q (Nat.pos_iff_ne_zero.mp ha))
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hq_dvd_xr] at hmod1
      exact hq.ne_one (Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero hmod1.symm))
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ₀ : IsPrimitiveRoot ζ₀ r := Complex.isPrimitiveRoot_exp r hr_pos.ne'
  let S := Algebra.adjoin ℤ ({ζ₀} : Set ℂ)
  have hnoeth_S : IsNoetherianRing S :=
    have : Algebra.FiniteType ℤ S := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ζ₀)
    Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨𝔮, h𝔮, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(q : S)})
    (mt Ideal.span_singleton_eq_top.mp (not_isUnit_prime_of_adjoin_root hr_pos hq))
  have hq_mem : (q : S) ∈ 𝔮 := hle (Ideal.mem_span_singleton_self (q : S))
  let ζS : S := ⟨ζ₀, Algebra.subset_adjoin (Set.mem_singleton ζ₀)⟩
  have hζS_pow : ζS ^ r = 1 := Subtype.ext hζ₀.pow_eq_one
  have hζS_sum : ∀ k : ℕ, 0 < k → k < r → ∑ i ∈ Finset.range r, (ζS ^ k) ^ i = 0 :=
    fun k hk0 hkr ↦ Subtype.ext <| by
      push_cast
      have hmul : (ζ₀ ^ k - 1) * ∑ i ∈ Finset.range r, (ζ₀ ^ k) ^ i = 0 := by
        rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left
        (sub_ne_zero.mpr (hζ₀.pow_ne_one_of_pos_of_lt hk0.ne' hkr))
  let z : ℤ := (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) *
    classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g)
  have hz_mem : ∀ N : ℕ, (z : S) ∈ 𝔮 ^ N := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · let A := S ⧸ 𝔮 ^ N
      have : IsLocalRing A := isLocalRing_quotient_pow h𝔮 hN
      have : CharP (IsLocalRing.ResidueField A) q := charP_residueField_quotient_pow h𝔮 hN hq hq_mem
      have : NeZero r := ⟨hr_pos.ne'⟩; let φ : S →+* A := Ideal.Quotient.mk (𝔮 ^ N)
      have hr_unit : IsUnit (r : A) := isUnit_natCast_quotient_pow_of_coprime h𝔮 N hqr hq_mem
      let rInv : A := (hr_unit.unit⁻¹ : Aˣ)
      have hrInv : rInv * (r : A) = 1 := by
        change ((hr_unit.unit⁻¹ * hr_unit.unit : Aˣ) : A) = 1; simp
      let ζ : A := φ ζS; let ζInv : A := φ (ζS ^ (r - 1))
      have hζ_mul : ζ * ζInv = 1 := by
        rw [← map_mul, ← pow_succ', Nat.sub_add_cancel hr_pos, hζS_pow, map_one]
      have hζ_pow : ζ ^ r = 1 := by rw [← map_pow, hζS_pow, map_one]
      have hsum_zero : ∀ k : ℕ, 0 < k → k < r → ∑ i ∈ Finset.range r, (ζ ^ k) ^ i = 0 :=
        fun k hk0 hkr ↦ by
          have hcast : ∀ i : ℕ, (ζ ^ k) ^ i = φ ((ζS ^ k) ^ i) := fun i ↦ by simp [ζ]
          simp_rw [hcast, ← map_sum, hζS_sum k hk0 hkr, map_zero]
      let uA : MonoidAlgebra A G := mapRingHom G (Int.castRingHom A) (u : MonoidAlgebra ℤ G)
      have huA_n : uA ^ n = 1 := by
        have hu1 : ((u : MonoidAlgebra ℤ G) ^ n) = 1 := by norm_cast; rw [hun]; rfl
        rw [← map_pow (mapRingHom G (Int.castRingHom A)), hu1, map_one]
      have htrace_zero := trace_mulLeft_mulRight_eq_zero_of_local hq ha hr_pos hmr hnr hxy
        rInv hrInv ζ ζInv hζ_mul hζ_pow hsum_zero huA_n hh₀ rfl
      have htrace_val : LinearMap.trace A (MonoidAlgebra A G)
          (LinearMap.mulLeft A uA * LinearMap.mulRight A (single g⁻¹ (1 : A))) =
          ((z : ℤ) : A) := by
        dsimp only [z]
        rw [trace_mulLeft_mul_mulRight (u : MonoidAlgebra ℤ G) g,
          ← sum_coeff_conj_eq_card_centralizer_mul_classTrace (u : MonoidAlgebra ℤ G) g]
        push_cast; rfl
      have hzA : ((z : S) : A) = 0 := by
        change φ (z : S) = 0
        rw [show φ (z : S) = ((z : ℤ) : A) by simp, ← htrace_val, htrace_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzA
  have hz_inf : (z : S) ∈ ⨅ N : ℕ, 𝔮 ^ N := Ideal.mem_iInf.mpr hz_mem
  rw [Ideal.iInf_pow_eq_bot_of_isDomain 𝔮 h𝔮.ne_top, Ideal.mem_bot] at hz_inf
  have hz0 : z = 0 := Int.cast_injective (α := S) (by simpa using hz_inf)
  have hcard_pos : (0 : ℤ) < (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℤ) := by
    exact_mod_cast Nat.card_pos (α := ↥(Subgroup.centralizer ({g} : Set G)))
  exact (mul_eq_zero.mp hz0).resolve_left hcard_pos.ne'

/-- **Order-of-unit form of the torsion-unit partial-augmentation support theorem**: if `u` is a
torsion unit in `(MonoidAlgebra ℤ G)ˣ` for a finite group `G`, and `g : G` has order not dividing
`orderOf u`, then `classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) = 0`. -/
theorem classTraceLinearMap_eq_zero_of_not_orderOf_dvd_orderOf {G : Type*} [Group G] [Finite G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hfin : IsOfFinOrder u) {g : G} (hdvd : ¬ orderOf g ∣ orderOf u) :
    classTraceLinearMap ℤ G (u : MonoidAlgebra ℤ G) (ConjClasses.mk g) = 0 :=
  classTraceLinearMap_eq_zero_of_not_orderOf_dvd hfin.orderOf_pos (pow_orderOf_eq_one u) hdvd

/-- **Non-vacuity witness on `Equiv.Perm (Fin 3)`**: the transposition `σ = Equiv.swap 0 1` defines
a torsion unit `u = (of ℤ (Equiv.Perm (Fin 3))).toHomUnits σ` of order `2` in `(ℤ[S₃])ˣ`, the
`3`-cycle `g = Equiv.swap 0 1 * Equiv.swap 1 2` has order `3`,
`classTraceLinearMap ℤ (Equiv.Perm (Fin 3)) u` vanishes on `ConjClasses.mk g` (as `¬ 3 ∣ 2`), and
takes value `1` on `ConjClasses.mk σ`. -/
theorem classTraceLinearMap_perm_fin_three_torsion_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let u : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ := (of ℤ (Equiv.Perm (Fin 3))).toHomUnits σ
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    orderOf σ = 2 ∧ orderOf u = 2 ∧ orderOf g = 3 ∧
      classTraceLinearMap ℤ (Equiv.Perm (Fin 3)) (u : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
        (ConjClasses.mk g) = 0 ∧
      classTraceLinearMap ℤ (Equiv.Perm (Fin 3)) (u : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))
        (ConjClasses.mk σ) = 1 := by
  intro σ u g
  have hord_σ : orderOf σ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hu2 : u ^ 2 = 1 := by
    rw [← map_pow, show σ ^ 2 = 1 by decide, map_one]
  have hu1 : u ≠ 1 := fun h ↦ by
    have hu' := congrArg (fun x : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ ↦
      ((x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))).coeff σ) h
    rw [MonoidHom.coe_toHomUnits, of_apply, coeff_single, Finsupp.single_eq_same, Units.val_one,
      one_def, coeff_single, Finsupp.single_eq_of_ne (by decide)] at hu'
    exact one_ne_zero hu'
  have hord_u : orderOf u = 2 := orderOf_eq_prime hu2 hu1
  have hord_g : orderOf g = 3 := orderOf_eq_prime (by decide) (by decide)
  have hdvd : ¬ orderOf g ∣ orderOf u := by rw [hord_g, hord_u]; decide
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hu2⟩
  refine ⟨hord_σ, hord_u, hord_g, classTraceLinearMap_eq_zero_of_not_orderOf_dvd_orderOf hfin hdvd,
    ?_⟩
  rw [MonoidHom.coe_toHomUnits, of_apply, classTraceLinearMap_single, Finsupp.single_eq_same]

end MonoidAlgebra
