/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Bounded-Degree Local Algebraicity, Algebraic Eigenspaces, and Hahn–Banach Separation

Bounded-degree Kaplansky local algebraicity over arbitrary fields, infinite-dimensional
eigenspace and eigenvector criteria for algebraic endomorphisms, and the normed-space
Hahn–Banach separation, compact-inclusion, and dual precomposition tools for elementary operators.

## Main results

- `PaperLib.Module.End.not_linearIndependent_pow_iff_exists_aeval_eq_zero`,
  `PaperLib.Module.End.exists_monic_aeval_eq_zero_of_forall_not_linearIndependent`
- `PaperLib.Module.End.exists_infiniteDimensional_ker_of_mul_eq_zero`,
  `PaperLib.Module.End.exists_infiniteDimensional_ker_of_isNilpotent`,
  `PaperLib.Module.End.exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero`,
  `PaperLib.Module.End.exists_eigenvector_of_aeval_eq_zero`
- `PaperLib.ContinuousLinearMap.exists_monic_aeval_eq_zero_of_forall_not_linearIndependent`,
  `PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero`,
  `PaperLib.ContinuousLinearMap.not_finiteDimensional_strongDual`,
  `PaperLib.ContinuousLinearMap.finiteDimensional_of_isClosed_of_isCompactOperator_subtypeL`,
  `PaperLib.ContinuousLinearMap.exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero`,
  `PaperLib.ContinuousLinearMap.exists_eigenvector_of_aeval_eq_zero`,
  `PaperLib.ContinuousLinearMap.exists_infiniteDimensional_ker_precomp_sub_smul`,
  `PaperLib.ContinuousLinearMap.exists_ne_zero_comp_eq_smul_of_pow_eq_zero`
- `PaperLib.ContinuousLinearMap.exists_locallyAlgebraic_nilpotent_prod_complex`,
  `PaperLib.Module.End.not_algebraic_mulLeft_X_polynomial_complex`,
  `PaperLib.Module.End.locallyAlgebraic_not_algebraic_derivative_polynomial_complex`

## References

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991.
- B. Aupetit, *An improvement of Kaplansky's lemma on locally algebraic operators*,
  Studia Math. 88 (1988), no. 3, 275–278, DOI: `10.4064/sm-88-3-275-278`.
- F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967.
-/

public section

open scoped Polynomial

namespace PaperLib.Module.End

open _root_.Module.End

section Kaplansky

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma aeval_sum_fin_apply (T : Module.End K V) (v : V) (n : ℕ) (g : Fin (n + 1) → K) :
    Polynomial.aeval T (∑ i : Fin (n + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)) v =
      ∑ i : Fin (n + 1), g i • (T ^ (i : ℕ)) v := by
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]

/-- A vector `v` has linearly dependent `T`-orbit `(v, T v, ..., T^n v)` if and only if there
exists a nonzero polynomial `p ∈ K[X]` of degree at most `n` with `p(T) v = 0`. -/
theorem not_linearIndependent_pow_iff_exists_aeval_eq_zero (T : Module.End K V) (v : V) (n : ℕ) :
    ¬ LinearIndependent K (fun i : Fin (n + 1) ↦ (T ^ (i : ℕ)) v) ↔
      ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ Polynomial.aeval T p v = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨g, hsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h
    let p : K[X] := ∑ i : Fin (n + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
    refine ⟨p, fun hp0 ↦ hi₀ ?_, Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (g i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.isLt),
      by rw [aeval_sum_fin_apply, hsum]⟩
    simpa [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] using
      show p.coeff (i₀ : ℕ) = 0 by rw [hp0]; simp
  · rintro ⟨p, hp, hdeg, hv⟩
    refine Fintype.not_linearIndependent_iff.mpr ⟨fun i ↦ p.coeff (i : ℕ), ?_,
      ⟨p.natDegree, Nat.lt_succ_of_le hdeg⟩, Polynomial.leadingCoeff_ne_zero.mpr hp⟩
    rw [← aeval_sum_fin_apply,
      Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C (p.coeff k) * Polynomial.X ^ k) (n + 1),
      ← p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg), hv]

private lemma exists_pow_mul_not_dvd {r f : K[X]} (hr : Irreducible r) (hf : f ≠ 0) :
    ∃ a : ℕ, ∃ f' : K[X], f = r ^ a * f' ∧ ¬ r ∣ f' := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases hdvd : r ∣ f
    · obtain ⟨g, rfl⟩ := hdvd
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf
      have hg_lt : g.natDegree < d := by
        have := hr.natDegree_pos; rw [← hn, Polynomial.natDegree_mul hr.ne_zero hg0]; omega
      obtain ⟨a, f', rfl, hndvd⟩ := ih g.natDegree hg_lt hg0 rfl
      exact ⟨a + 1, f', by ring, hndvd⟩
    · exact ⟨0, f, by simp, hdvd⟩

private lemma exists_coprime_dvd_of_ne_zero {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ p₁ q₁ : K[X], p₁ ∣ p ∧ q₁ ∣ q ∧ IsCoprime p₁ q₁ ∧ p ∣ p₁ * q₁ ∧ q ∣ p₁ * q₁ := by
  induction hk : p.natDegree + q.natDegree using Nat.strong_induction_on generalizing p q with
  | ind k ih =>
    by_cases hcommon : ∃ r : K[X], Irreducible r ∧ r ∣ p ∧ r ∣ q
    · obtain ⟨r, hr, hrp, _⟩ := hcommon
      obtain ⟨a, p', hp_eq, hndvd_p'⟩ := exists_pow_mul_not_dvd hr hp
      obtain ⟨b, q', hq_eq, hndvd_q'⟩ := exists_pow_mul_not_dvd hr hq
      have hp'0 : p' ≠ 0 := fun h0 ↦ hp (by simp [hp_eq, h0])
      have hq'0 : q' ≠ 0 := fun h0 ↦ hq (by simp [hq_eq, h0])
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦
        hndvd_p' ((by simpa [ha0] using hp_eq : p = p') ▸ hrp)
      have hlt : p'.natDegree + q'.natDegree < k := by
        rw [← hk, hp_eq, hq_eq, Polynomial.natDegree_mul (pow_ne_zero a hr.ne_zero) hp'0,
          Polynomial.natDegree_mul (pow_ne_zero b hr.ne_zero) hq'0, Polynomial.natDegree_pow]
        have := Nat.mul_pos ha_pos hr.natDegree_pos; omega
      obtain ⟨p₁', q₁', hp₁', hq₁', hcop', hp'_dvd, hq'_dvd⟩ :=
        ih (p'.natDegree + q'.natDegree) hlt hp'0 hq'0 rfl
      have hcop_rp₁' := (hr.isCoprime_or_dvd p₁').resolve_right fun h ↦ hndvd_p' (h.trans hp₁')
      have hcop_rq₁' := (hr.isCoprime_or_dvd q₁').resolve_right fun h ↦ hndvd_q' (h.trans hq₁')
      by_cases hba : b ≤ a
      · exact ⟨r ^ a * p₁', q₁', hp_eq ▸ mul_dvd_mul_left (r ^ a) hp₁',
          hq_eq ▸ hq₁'.trans (dvd_mul_left q' (r ^ b)), hcop_rq₁'.pow_left.mul_left hcop',
          by rw [hp_eq, mul_assoc]; exact mul_dvd_mul_left (r ^ a) hp'_dvd,
          by rw [hq_eq, mul_assoc]; exact mul_dvd_mul (pow_dvd_pow r hba) hq'_dvd⟩
      · exact ⟨p₁', r ^ b * q₁', hp_eq ▸ hp₁'.trans (dvd_mul_left p' (r ^ a)),
          hq_eq ▸ mul_dvd_mul_left (r ^ b) hq₁', hcop_rp₁'.pow_left.symm.mul_right hcop',
          by rw [hp_eq, mul_left_comm]
             exact mul_dvd_mul (pow_dvd_pow r (Nat.le_of_not_ge hba)) hp'_dvd,
          by rw [hq_eq, mul_left_comm]; exact mul_dvd_mul_left (r ^ b) hq'_dvd⟩
    · push Not at hcommon
      exact ⟨p, q, dvd_refl p, dvd_refl q,
        isCoprime_of_irreducible_dvd (fun ⟨h0, _⟩ ↦ hp h0) hcommon,
        dvd_mul_right p q, dvd_mul_left q p⟩

private lemma exists_monic_annihilator (T : Module.End K V) (v : V) {n : ℕ}
    (hv : ¬ LinearIndependent K (fun i : Fin (n + 1) ↦ (T ^ (i : ℕ)) v)) :
    ∃ m : K[X], m.Monic ∧ m.natDegree ≤ n ∧
      ∀ f : K[X], Polynomial.aeval T f v = 0 ↔ m ∣ f := by
  obtain ⟨p₀, hp₀_ne, hp₀_deg, hp₀_ann⟩ :=
    (not_linearIndependent_pow_iff_exists_aeval_eq_zero T v n).mp hv
  let I : Ideal K[X] :=
    { carrier := {f : K[X] | Polynomial.aeval T f v = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change Polynomial.aeval T (a + b) v = 0
        rw [map_add, LinearMap.add_apply, show Polynomial.aeval T a v = 0 from ha,
          show Polynomial.aeval T b v = 0 from hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by
        change Polynomial.aeval T (c * x) v = 0
        rw [map_mul, mul_apply_eq_comp, show Polynomial.aeval T x v = 0 from hx, map_zero] }
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  have hg_iff : ∀ f : K[X], Polynomial.aeval T f v = 0 ↔ g ∣ f := fun f ↦ by
    change f ∈ I ↔ g ∣ f; rw [hg, Ideal.mem_span_singleton]
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun hg0 ↦
    hp₀_ne (zero_dvd_iff.mp (hg0 ▸ (hg_iff p₀).mp hp₀_ann))
  let m : K[X] := g * Polynomial.C g.leadingCoeff⁻¹
  have hm_iff : ∀ f : K[X], Polynomial.aeval T f v = 0 ↔ m ∣ f := fun f ↦ (hg_iff f).trans
    (associated_mul_unit_left g _ (Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)))).symm.dvd_iff_dvd_left
  refine ⟨m, ?_, (Polynomial.natDegree_le_of_dvd ((hm_iff p₀).mp hp₀_ann) hp₀_ne).trans hp₀_deg,
    hm_iff⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_inv_cancel₀ hlc]

/-- **Bounded-degree Kaplansky local algebraicity theorem** (arbitrary field): if every vector
`v` of a `K`-vector space `V` has linearly dependent `T`-orbit `(v, T v, ..., T^n v)`, then `T`
is annihilated by a single monic polynomial `p ∈ K[X]` of degree at most `n`. -/
theorem exists_monic_aeval_eq_zero_of_forall_not_linearIndependent (T : Module.End K V) (n : ℕ)
    (h : ∀ v : V, ¬ LinearIndependent K (fun i : Fin (n + 1) ↦ (T ^ (i : ℕ)) v)) :
    ∃ p : K[X], p.Monic ∧ p.natDegree ≤ n ∧ Polynomial.aeval T p = 0 := by
  classical
  choose m hm_monic hm_deg hm_iff using fun v ↦ exists_monic_annihilator T v (h v)
  have hann {p r : K[X]} {u : V} (hmu : m u = p * r) (hr : r ≠ 0) (f : K[X]) :
      Polynomial.aeval T f (Polynomial.aeval T r u) = 0 ↔ p ∣ f := by
    rw [← mul_apply_eq_comp, ← map_mul, hm_iff u, hmu, mul_comm p r, mul_comm f r,
      mul_dvd_mul_iff_left hr]
  have hdiv {a b : K[X]} {u w : V} (hcab : IsCoprime a b)
      (hu : ∀ f, Polynomial.aeval T f u = 0 ↔ a ∣ f) (hw : Polynomial.aeval T b w = 0)
      (huw : Polynomial.aeval T (m (u + w)) (u + w) = 0) : a ∣ m (u + w) := by
    have h1 : Polynomial.aeval T (b * m (u + w)) (u + w) = 0 := by
      rw [map_mul, mul_apply_eq_comp, huw, map_zero]
    rw [map_add, show Polynomial.aeval T (b * m (u + w)) w = 0 by
      rw [mul_comm, map_mul, mul_apply_eq_comp, hw, map_zero], add_zero] at h1
    exact hcab.dvd_of_dvd_mul_left ((hu _).mp h1)
  have hcombine : ∀ x y : V, ∃ z : V, m x ∣ m z ∧ m y ∣ m z := fun x y ↦ by
    obtain ⟨p₁, q₁, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, hcop, hmx_dvd, hmy_dvd⟩ :=
      exists_coprime_dvd_of_ne_zero (hm_monic x).ne_zero (hm_monic y).ne_zero
    have hx' := hann hr₁ (fun h0 ↦ (hm_monic x).ne_zero (by simp [hr₁, h0]))
    have hy' := hann hr₂ (fun h0 ↦ (hm_monic y).ne_zero (by simp [hr₂, h0]))
    let x' := Polynomial.aeval T r₁ x; let y' := Polynomial.aeval T r₂ y
    have hz_ann : Polynomial.aeval T (m (x' + y')) (x' + y') = 0 := (hm_iff _ _).mpr (dvd_refl _)
    have hp₁_dvd := hdiv hcop hx' ((hy' q₁).mpr (dvd_refl _)) hz_ann
    have hq₁_dvd : q₁ ∣ m (x' + y') :=
      add_comm y' x' ▸ hdiv hcop.symm hy' ((hx' p₁).mpr (dvd_refl _)) (add_comm x' y' ▸ hz_ann)
    exact ⟨x' + y', hmx_dvd.trans (hcop.mul_dvd hp₁_dvd hq₁_dvd),
      hmy_dvd.trans (hcop.mul_dvd hp₁_dvd hq₁_dvd)⟩
  let P : ℕ → Prop := fun d ↦ ∃ v : V, (m v).natDegree = d
  obtain ⟨x₀, hx₀⟩ : P (Nat.findGreatest P n) :=
    Nat.findGreatest_spec (m := (m 0).natDegree) (hm_deg 0) ⟨0, rfl⟩
  refine ⟨m x₀, hm_monic x₀, hm_deg x₀, ?_⟩
  ext y
  obtain ⟨z, hxz, hyz⟩ := hcombine x₀ y
  have hzeq : m z = m x₀ := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (hm_monic x₀)
    (hm_monic z) hxz (hx₀ ▸ Nat.le_findGreatest (hm_deg z) ⟨z, rfl⟩)
  exact (hm_iff y (m x₀)).mpr (hzeq ▸ hyz)

end Kaplansky

section Eigenspace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma finiteDimensional_ker_mul {S₁ S₂ : Module.End K V}
    (h₁ : FiniteDimensional K (LinearMap.ker S₁))
    (h₂ : FiniteDimensional K (LinearMap.ker S₂)) :
    FiniteDimensional K (LinearMap.ker (S₁ * S₂)) := by
  let f : LinearMap.ker (S₁ * S₂) →ₗ[K] LinearMap.ker S₁ :=
    { toFun := fun x ↦ ⟨S₂ x.val, x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add S₂ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul S₂ c x.val) }
  let g : LinearMap.ker f →ₗ[K] LinearMap.ker S₂ :=
    { toFun := fun x ↦ ⟨x.val.val, Subtype.ext_iff.mp x.property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin_ker : FiniteDimensional K (LinearMap.ker f) := FiniteDimensional.of_injective g
    fun _ _ hab ↦ Subtype.ext (Subtype.ext (by simpa [g] using congrArg Subtype.val hab))
  have hfin_quot : FiniteDimensional K (LinearMap.ker (S₁ * S₂) ⧸ LinearMap.ker f) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

private lemma exists_linear_factor_of_natDegree_eq_succ [IsAlgClosed K] {q : K[X]} {d : ℕ}
    (hq : q ≠ 0) (hdeg : q.natDegree = d + 1) :
    ∃ (c : K) (r : K[X]), r ≠ 0 ∧ r.natDegree = d ∧ q = (Polynomial.X - Polynomial.C c) * r := by
  have hdeg_ne : q.degree ≠ 0 := fun h0 ↦ by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hdeg_ne
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hc
  have hr0 : r ≠ 0 := fun h0 ↦ hq (by simp [hr, h0])
  have hr_deg : r.natDegree = d := by
    have h1 : q.natDegree = (Polynomial.X - Polynomial.C c).natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr0]
    rw [Polynomial.natDegree_X_sub_C] at h1; omega
  exact ⟨c, r, hr0, hr_deg, hr⟩

private lemma eq_zero_of_aeval_natDegree_zero {T : Module.End K V} {q : K[X]} {v : V}
    (hq : q ≠ 0) (hdeg : q.natDegree = 0) (hqv : Polynomial.aeval T q v = 0) : v = 0 := by
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq (by rw [hqC, h0, map_zero])
  rw [hqC, Polynomial.aeval_C, Module.algebraMap_end_apply] at hqv
  exact (smul_eq_zero.mp hqv).resolve_left hc0

/-- If the product of two endomorphisms of an infinite-dimensional vector space vanishes, then at
least one factor has an infinite-dimensional kernel. -/
theorem exists_infiniteDimensional_ker_of_mul_eq_zero {S₁ S₂ : Module.End K V}
    (hV : ¬ FiniteDimensional K V) (hmul : S₁ * S₂ = 0) :
    ¬ FiniteDimensional K (LinearMap.ker S₁) ∨ ¬ FiniteDimensional K (LinearMap.ker S₂) := by
  by_contra h
  push Not at h
  have htop := finiteDimensional_ker_mul h.1 h.2
  rw [hmul, LinearMap.ker_zero] at htop
  exact hV (Module.Finite.equiv Submodule.topEquiv)

/-- Every nilpotent endomorphism of an infinite-dimensional vector space has an
infinite-dimensional kernel. -/
theorem exists_infiniteDimensional_ker_of_isNilpotent {T : Module.End K V}
    (hV : ¬ FiniteDimensional K V) (hT : IsNilpotent T) :
    ¬ FiniteDimensional K (LinearMap.ker T) := by
  obtain ⟨n, hn⟩ := hT
  intro hker
  have hpow : ∀ k : ℕ, FiniteDimensional K (LinearMap.ker (T ^ k)) := fun k ↦ by
    induction k with
    | zero =>
      rw [show LinearMap.ker (T ^ 0) = ⊥ by rw [pow_zero]; exact LinearMap.ker_id]; infer_instance
    | succ k ih => rw [pow_succ']; exact finiteDimensional_ker_mul hker ih
  have htop := hpow n
  rw [hn, LinearMap.ker_zero] at htop
  exact hV (Module.Finite.equiv Submodule.topEquiv)

/-- If an endomorphism `T` of an infinite-dimensional vector space over an algebraically closed
field `K` is annihilated by a nonzero polynomial `p ∈ K[X]`, then `T` has an eigenvalue `c : K`
whose eigenspace `ker (T - c • id)` is infinite-dimensional. -/
theorem exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero [IsAlgClosed K]
    {T : Module.End K V} {p : K[X]} (hV : ¬ FiniteDimensional K V) (hp : p ≠ 0)
    (hTp : Polynomial.aeval T p = 0) :
    ∃ c : K, ¬ FiniteDimensional K (LinearMap.ker (T - c • LinearMap.id)) := by
  by_contra hall
  push Not at hall
  have hfin_aeval : ∀ d : ℕ, ∀ q : K[X], q ≠ 0 → q.natDegree = d →
      FiniteDimensional K (LinearMap.ker (Polynomial.aeval T q)) := fun d ↦ by
    induction d with
    | zero =>
      intro q hq hdeg
      have hker : LinearMap.ker (Polynomial.aeval T q) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun v hv ↦ eq_zero_of_aeval_natDegree_zero hq hdeg hv
      rw [hker]; infer_instance
    | succ d ih =>
      intro q hq hdeg
      obtain ⟨c, r, hr0, hr_deg, hr⟩ := exists_linear_factor_of_natDegree_eq_succ hq hdeg
      rw [show Polynomial.aeval T q = (T - c • LinearMap.id) * Polynomial.aeval T r by
        rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl]
      exact finiteDimensional_ker_mul (hall c) (ih r hr0 hr_deg)
  have htop := hfin_aeval p.natDegree p hp rfl
  rw [hTp, LinearMap.ker_zero] at htop
  exact hV (Module.Finite.equiv Submodule.topEquiv)

/-- If an endomorphism `T` of a nontrivial vector space over an algebraically closed field `K` is
annihilated by a nonzero polynomial `p ∈ K[X]`, then `T` admits an eigenvector. -/
theorem exists_eigenvector_of_aeval_eq_zero [IsAlgClosed K] [Nontrivial V]
    {T : Module.End K V} {p : K[X]} (hp : p ≠ 0) (hTp : Polynomial.aeval T p = 0) :
    ∃ (c : K) (v : V), v ≠ 0 ∧ T v = c • v := by
  have hstep : ∀ d : ℕ, ∀ q : K[X], q ≠ 0 → q.natDegree = d →
      ∀ v : V, v ≠ 0 → Polynomial.aeval T q v = 0 →
        ∃ (c : K) (w : V), w ≠ 0 ∧ T w = c • w := fun d ↦ by
    induction d with
    | zero =>
      intro q hq hdeg v hv hqv
      exact absurd (eq_zero_of_aeval_natDegree_zero hq hdeg hqv) hv
    | succ d ih =>
      intro q hq hdeg v hv hqv
      obtain ⟨c, r, hr0, hr_deg, hr⟩ := exists_linear_factor_of_natDegree_eq_succ hq hdeg
      by_cases hr_zero : Polynomial.aeval T r v = 0
      · exact ih r hr0 hr_deg v hv hr_zero
      · refine ⟨c, Polynomial.aeval T r v, hr_zero, sub_eq_zero.mp ?_⟩
        have hmul : (T - c • LinearMap.id : Module.End K V) (Polynomial.aeval T r v) = 0 := by
          rw [← mul_apply_eq_comp, ← show Polynomial.aeval T q =
            (T - c • LinearMap.id) * Polynomial.aeval T r by
            rw [hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl, hqv]
        simpa [LinearMap.sub_apply] using hmul
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hstep p.natDegree p hp rfl v hv (by simp [hTp])

end Eigenspace

end PaperLib.Module.End

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section AlgebraBridge

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def toEndAlgHom : (E →L[𝕜] E) →ₐ[𝕜] Module.End 𝕜 E where
  toFun := ContinuousLinearMap.toLinearMap
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private lemma toLinearMap_pow_apply (T : E →L[𝕜] E) (k : ℕ) (x : E) :
    (T.toLinearMap ^ k) x = (T ^ k) x :=
  DFunLike.congr_fun (map_pow (toEndAlgHom (𝕜 := 𝕜) (E := E)) T k).symm x

private lemma aeval_toLinearMap (T : E →L[𝕜] E) (p : 𝕜[X]) :
    Polynomial.aeval T.toLinearMap p = (Polynomial.aeval T p).toLinearMap :=
  Polynomial.aeval_algHom_apply (toEndAlgHom (𝕜 := 𝕜) (E := E)) T p

/-- **Bounded-degree Kaplansky local algebraicity theorem** for continuous linear endomorphisms:
if every vector `x : E` has linearly dependent `T`-orbit `(x, T x, ..., T^n x)`, then `T` is
annihilated by a single monic polynomial `p ∈ 𝕜[X]` of degree at most `n`. -/
theorem exists_monic_aeval_eq_zero_of_forall_not_linearIndependent (T : E →L[𝕜] E) (n : ℕ)
    (h : ∀ x : E, ¬ LinearIndependent 𝕜 (fun i : Fin (n + 1) ↦ (T ^ (i : ℕ)) x)) :
    ∃ p : 𝕜[X], p.Monic ∧ p.natDegree ≤ n ∧ Polynomial.aeval T p = 0 := by
  have hlin : ∀ x : E,
      ¬ LinearIndependent 𝕜 (fun i : Fin (n + 1) ↦ (T.toLinearMap ^ (i : ℕ)) x) := fun x ↦ by
    rw [show (fun i : Fin (n + 1) ↦ (T.toLinearMap ^ (i : ℕ)) x) =
        (fun i : Fin (n + 1) ↦ (T ^ (i : ℕ)) x) from
      funext fun i ↦ toLinearMap_pow_apply T (i : ℕ) x]
    exact h x
  obtain ⟨p, hmonic, hdeg, hp⟩ :=
    PaperLib.Module.End.exists_monic_aeval_eq_zero_of_forall_not_linearIndependent
      T.toLinearMap n hlin
  exact ⟨p, hmonic, hdeg, by ext x; simpa [aeval_toLinearMap] using DFunLike.congr_fun hp x⟩

end AlgebraBridge

section HahnBanachAndCompact

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_dual_kronecker {m : ℕ} {v : Fin m → F} (hv : LinearIndependent 𝕜 v)
    (i : Fin m) : ∃ g : StrongDual 𝕜 F, ∀ j : Fin m, g (v j) = if j = i then 1 else 0 := by
  classical
  let p : Subspace 𝕜 F := Submodule.span 𝕜 (Set.range v)
  let b : Module.Basis (Fin m) 𝕜 p := Module.Basis.span hv
  have hfin : FiniteDimensional 𝕜 p := Module.Finite.of_basis b
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq p
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  refine ⟨g, fun j ↦ ?_⟩
  rw [← Module.Basis.coe_span_apply hv j, hg (b j)]
  change b.coord i (b j) = if j = i then 1 else 0
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

/-- Given a linearly independent `(n + 1)`-tuple `v : Fin (n + 1) → F` in a normed space over
`ℝ` or `ℂ`, Hahn–Banach yields a continuous linear functional `g : StrongDual 𝕜 F` equal to `1`
on `v (Fin.last n)` and `0` on `v j.castSucc` for all `j : Fin n`. -/
theorem exists_dual_apply_last_one_and_castSucc_zero {n : ℕ} {v : Fin (n + 1) → F}
    (hv : LinearIndependent 𝕜 v) :
    ∃ g : StrongDual 𝕜 F, g (v (Fin.last n)) = 1 ∧ ∀ j : Fin n, g (v j.castSucc) = 0 := by
  obtain ⟨g, hg⟩ := exists_dual_kronecker hv (Fin.last n)
  exact ⟨g, by simpa using hg (Fin.last n),
    fun j ↦ by simpa [Fin.castSucc_ne_last j] using hg j.castSucc⟩

/-- The strong dual of an infinite-dimensional normed space over `ℝ` or `ℂ` is
infinite-dimensional. -/
theorem not_finiteDimensional_strongDual (hE : ¬ FiniteDimensional 𝕜 E) :
    ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 E) := by
  classical
  intro hDual
  let d : ℕ := Module.finrank 𝕜 (StrongDual 𝕜 E)
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    not_finite_iff_infinite.mp fun _ ↦ hE (Module.Finite.of_basis b)
  let emb : Fin (d + 1) ↪ Module.Basis.ofVectorSpaceIndex 𝕜 E :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  have hv : LinearIndependent 𝕜 (b ∘ emb) := b.linearIndependent.comp emb emb.injective
  choose g hg using fun i ↦ exists_dual_kronecker hv i
  have hg_li : LinearIndependent 𝕜 g := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h1 : (∑ k : Fin (d + 1), c k • g k) ((b ∘ emb) i) = 0 := by rw [hc]; rfl
    rw [FunLike.coe_sum, Finset.sum_apply] at h1
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hg] at h1
    simpa using h1
  have hle := hg_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- If a closed submodule `V` of a normed space over `ℝ` or `ℂ` has compact inclusion
`V.subtypeL : V →L[𝕜] E`, then `V` is finite-dimensional. -/
theorem finiteDimensional_of_isClosed_of_isCompactOperator_subtypeL {V : Submodule 𝕜 E}
    (hV : IsClosed (V : Set E)) (hcomp : IsCompactOperator V.subtypeL) :
    FiniteDimensional 𝕜 V :=
  FiniteDimensional.of_isCompactOperator_id (hcomp.codRestrict (fun x : V ↦ x.property) hV)

end HahnBanachAndCompact

section ComplexEigenspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If a continuous linear endomorphism `T : E →L[ℂ] E` of an infinite-dimensional complex normed
space is annihilated by a nonzero polynomial `p ∈ ℂ[X]`, then `T` admits an eigenvalue `c : ℂ`
whose eigenspace `ker (T - c • id)` is infinite-dimensional. -/
theorem exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero {T : E →L[ℂ] E} {p : ℂ[X]}
    (hE : ¬ FiniteDimensional ℂ E) (hp : p ≠ 0) (hTp : Polynomial.aeval T p = 0) :
    ∃ c : ℂ,
      ¬ FiniteDimensional ℂ (LinearMap.ker (T - c • ContinuousLinearMap.id ℂ E).toLinearMap) :=
  PaperLib.Module.End.exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero hE hp
    (by rw [aeval_toLinearMap, hTp]; rfl)

/-- If a continuous linear endomorphism `T : E →L[ℂ] E` of a nontrivial complex normed space is
annihilated by a nonzero polynomial `p ∈ ℂ[X]`, then `T` admits an eigenvector. -/
theorem exists_eigenvector_of_aeval_eq_zero [Nontrivial E] {T : E →L[ℂ] E} {p : ℂ[X]}
    (hp : p ≠ 0) (hTp : Polynomial.aeval T p = 0) :
    ∃ (c : ℂ) (x : E), x ≠ 0 ∧ T x = c • x :=
  PaperLib.Module.End.exists_eigenvector_of_aeval_eq_zero hp (by rw [aeval_toLinearMap, hTp]; rfl)

end ComplexEigenspace

section PrecompDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma precomp_pow (S : E →L[𝕜] E) (k : ℕ) :
    (precomp 𝕜 S : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ^ k = precomp 𝕜 (S ^ k) := by
  induction k with
  | zero => ext f x; rfl
  | succ k ih => rw [pow_succ, ih, pow_succ']; ext f x; rfl

/-- If `T : E →L[𝕜] E` on an infinite-dimensional normed space over `ℝ` or `ℂ` satisfies
`(T - c • id) ^ n = 0`, then precomposition by `T - c • id` on `StrongDual 𝕜 E` has an
infinite-dimensional kernel. -/
theorem exists_infiniteDimensional_ker_precomp_sub_smul {T : E →L[𝕜] E} {c : 𝕜} {n : ℕ}
    (hE : ¬ FiniteDimensional 𝕜 E) (hn : (T - c • ContinuousLinearMap.id 𝕜 E) ^ n = 0) :
    ¬ FiniteDimensional 𝕜
      (LinearMap.ker (precomp 𝕜 (T - c • ContinuousLinearMap.id 𝕜 E) :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E).toLinearMap) :=
  PaperLib.Module.End.exists_infiniteDimensional_ker_of_isNilpotent
    (not_finiteDimensional_strongDual hE)
    ⟨n, by ext f x; rw [toLinearMap_pow_apply, precomp_pow, hn]; simp⟩

/-- If `T : E →L[𝕜] E` on a nontrivial normed space over `ℝ` or `ℂ` satisfies
`(T - c • id) ^ n = 0`, then there exists a nonzero continuous linear functional
`f : StrongDual 𝕜 E` with `f.comp T = c • f`. -/
theorem exists_ne_zero_comp_eq_smul_of_pow_eq_zero [Nontrivial E] {T : E →L[𝕜] E} {c : 𝕜} {n : ℕ}
    (hn : (T - c • ContinuousLinearMap.id 𝕜 E) ^ n = 0) :
    ∃ f : StrongDual 𝕜 E, f ≠ 0 ∧ f.comp T = c • f := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨g, hg_norm, _⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
  let P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 (T - c • ContinuousLinearMap.id 𝕜 E)
  have hex : ∃ m : ℕ, (P ^ m) g = 0 := ⟨n, by rw [precomp_pow, hn]; ext x; simp⟩
  have hk_spec : (P ^ Nat.find hex) g = 0 := Nat.find_spec hex
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun hk0 ↦ by
    rw [hk0, pow_zero] at hk_spec; simp [show g = 0 from hk_spec] at hg_norm
  refine ⟨(P ^ m) g, Nat.find_min hex (hm ▸ Nat.lt_succ_self m), ?_⟩
  have hPf : P ((P ^ m) g) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ', ← Nat.succ_eq_add_one, ← hm]; exact hk_spec
  ext x
  exact sub_eq_zero.mp (by simpa [P] using DFunLike.congr_fun hPf x)

end PrecompDual

/-- Non-vacuity witness: there exists a nonzero nilpotent continuous linear endomorphism of
`ℂ × ℂ` of local degree at most `2`, annihilated by `X ^ 2`. -/
theorem exists_locallyAlgebraic_nilpotent_prod_complex :
    ∃ T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), T ≠ 0 ∧
      (∀ x : ℂ × ℂ, ¬ LinearIndependent ℂ (fun i : Fin 3 ↦ (T ^ (i : ℕ)) x)) ∧
      Polynomial.aeval T (Polynomial.X ^ 2 : ℂ[X]) = 0 := by
  let T := (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have haeval : Polynomial.aeval T (Polynomial.X ^ 2 : ℂ[X]) = 0 := by
    simpa using (show T ^ 2 = 0 by ext <;> simp [T, pow_two])
  refine ⟨T, fun h0 ↦ by simpa [T] using DFunLike.congr_fun h0 (0, 1), fun x ↦ ?_, haeval⟩
  rw [show (fun i : Fin 3 ↦ (T ^ (i : ℕ)) x) = (fun i : Fin 3 ↦ (T.toLinearMap ^ (i : ℕ)) x) from
    funext fun i ↦ (toLinearMap_pow_apply T (i : ℕ) x).symm]
  exact (PaperLib.Module.End.not_linearIndependent_pow_iff_exists_aeval_eq_zero
    T.toLinearMap x 2).mpr
    ⟨Polynomial.X ^ 2, pow_ne_zero 2 Polynomial.X_ne_zero, by simp,
      by rw [aeval_toLinearMap, haeval]; rfl⟩

end PaperLib.ContinuousLinearMap

namespace PaperLib.Module.End

open _root_.Module.End

/-- Non-algebraic witness: multiplication by `X` on `ℂ[X]` has linearly independent power orbits
on `1` of every finite length and is annihilated by no nonzero polynomial. -/
theorem not_algebraic_mulLeft_X_polynomial_complex :
    (∀ n : ℕ, LinearIndependent ℂ
      (fun i : Fin (n + 1) ↦ ((LinearMap.mulLeft ℂ (Polynomial.X : ℂ[X])) ^ (i : ℕ)) 1)) ∧
      ∀ p : ℂ[X], p ≠ 0 →
        Polynomial.aeval (LinearMap.mulLeft ℂ (Polynomial.X : ℂ[X])) p ≠ 0 := by
  let M : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ Polynomial.X
  have hpow : ∀ k : ℕ, (M ^ k) (1 : ℂ[X]) = Polynomial.X ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [M, pow_succ']
  have haeval_one : ∀ p : ℂ[X], Polynomial.aeval M p (1 : ℂ[X]) = p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, mul_apply_eq_comp, hpow, Module.algebraMap_end_apply,
        Polynomial.smul_eq_C_mul]
  refine ⟨fun n ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_,
    fun p hp h0 ↦ hp (by rw [← haeval_one p, h0]; rfl)⟩
  have hsum : ∑ j : Fin (n + 1), c j • (Polynomial.X ^ (j : ℕ) : ℂ[X]) = 0 := by
    simpa [hpow] using hc
  simpa [Polynomial.coeff_X_pow, Fin.val_inj] using
    show (∑ j : Fin (n + 1), c j • (Polynomial.X ^ (j : ℕ) : ℂ[X])).coeff (i : ℕ) = 0 by
      rw [hsum]; simp

/-- Sharpness witness for the uniform degree bound: differentiation `Polynomial.derivative` on
`ℂ[X]` is locally algebraic (every polynomial is annihilated by a power of `derivative`), yet no
nonzero polynomial annihilates `Polynomial.derivative` globally. -/
theorem locallyAlgebraic_not_algebraic_derivative_polynomial_complex :
    (∀ f : ℂ[X], ∃ n : ℕ,
      ¬ LinearIndependent ℂ (fun i : Fin (n + 1) ↦ (Polynomial.derivative ^ (i : ℕ)) f)) ∧
      ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval (Polynomial.derivative : Module.End ℂ ℂ[X]) p ≠ 0 := by
  have hpow (k : ℕ) (f : ℂ[X]) :
      ((Polynomial.derivative : Module.End ℂ ℂ[X]) ^ k) f = Polynomial.derivative^[k] f :=
    pow_apply_eq_iterate Polynomial.derivative k f
  refine ⟨fun f ↦ ⟨f.natDegree + 1, (not_linearIndependent_pow_iff_exists_aeval_eq_zero
      (Polynomial.derivative : Module.End ℂ ℂ[X]) f (f.natDegree + 1)).mpr
      ⟨Polynomial.X ^ (f.natDegree + 1), pow_ne_zero _ Polynomial.X_ne_zero, by simp, by
        rw [map_pow, Polynomial.aeval_X, hpow]
        exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self f.natDegree)⟩⟩,
    fun p hp h0 ↦ ?_⟩
  set d := p.natDegree
  have heval : (Polynomial.aeval (Polynomial.derivative : Module.End ℂ ℂ[X]) p
      (Polynomial.X ^ d)).coeff 0 = 0 := by rw [h0]; simp
  have hsum : Polynomial.aeval (Polynomial.derivative : Module.End ℂ ℂ[X]) p (Polynomial.X ^ d) =
      ∑ k ∈ Finset.range (d + 1),
        p.coeff k • Polynomial.derivative^[k] (Polynomial.X ^ d : ℂ[X]) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, hpow, d]
  rw [hsum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d] at heval
  · simp only [Polynomial.lcoeff_apply, Polynomial.iterate_derivative_X_pow_eq_smul,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Nat.descFactorial_self, Nat.sub_self,
        pow_zero,
      (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), mul_one] at heval
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) heval
  · intro k hk hkd
    simp [Polynomial.lcoeff_apply, Polynomial.iterate_derivative_X_pow_eq_smul,
      Polynomial.coeff_X_pow,
      Nat.ne_of_lt (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        hkd))]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

end PaperLib.Module.End
