/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import PaperLib.NumberTheory.Padics.KubotaLeopoldt
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.TowerCoordinates

/-!
# Bernoulli Distributions, Regularized Measures, and Volkenborn--Mazur Relations

For a prime $p$ and $k \ge 0$, `PadicInt.bernoulliDist` defines $E_k(a + p^n\mathbb{Z}_p) =
p^{n(k-1)} B_k(\{a\}_{p^n}/p^n)$, extending to `PadicInt.bernoulliDistribution` on
`LocallyConstant ℤ_[p] ℚ`. For $p \nmid c$, `PadicInt.bernoulliRegDist` defines $E_{k,c}$, whose
values for odd $p \ne 2$, $k \ge 1$ are $p$-integral and satisfy $E_{k,c} \equiv k a^{k-1}
E_{1,c} \pmod{p^n}$, yielding `PadicInt.bernoulliRegMeasure` in `D(ℤ_[p], ℤ_[p])` with
$E_{k,c} = k x^{k-1} E_{1,c}$ and $E_{1,c} = \mu_{1,c}$ (`AbstractMeasure.mazurBernoulliMeasure`).
Integration by parts for $F \in C^1(\mathbb{Z}_p, \mathbb{Q}_p)$ evaluates
`AbstractMeasure.kubotaLeopoldtNumerator c 1`.

## Main declarations

* `AbstractMeasure.compatible_of_step`, `AbstractMeasure.padicMeasureOfCompatible`,
  `AbstractMeasure.finiteProjection_padicMeasureOfCompatible`,
  `AbstractMeasure.padicMeasureOfCompatible_fiberIndicator`,
  `AbstractMeasure.padicMeasure_ext_fiberIndicator`,
  `AbstractMeasure.tendsto_sum_fiberIndicator_of_opNorm_le_one`.
* `PadicInt.bernoulliDist`, `PadicInt.bernoulliDistribution`, `PadicInt.sum_bernoulliDist_succ`,
  `PadicInt.sum_bernoulliDist_of_le`, `PadicInt.intUnit`, `PadicInt.bernoulliRegDist`,
  `PadicInt.bernoulliRegDistribution`, `PadicInt.sum_bernoulliRegDist_succ`,
  `PadicInt.sum_bernoulliRegDist_of_le`, `PadicInt.norm_bernoulliRegDist_le_one`,
  `PadicInt.norm_bernoulliRegDist_sub_mul_le`, `PadicInt.bernoulliRegMeasure`,
  `PadicInt.bernoulliRegMeasureQ`, `PadicInt.bernoulliRegMeasure_eq_weight`,
  `PadicInt.bernoulliRegMeasure_one_ordinaryMoment`, `PadicInt.bernoulliRegMeasure_one_eq_mazur`,
  `PadicInt.integral_padicDeriv_bernoulliRegMeasure_eq_volkenbornIntegral`.
* `AbstractMeasure.kubotaLeopoldtNumerator_one_eq`,
  `AbstractMeasure.kubotaLeopoldtNumerator_one_eq_log`.

## References

* Heiko Knospe, *A note on regularized Bernoulli distributions and p-adic Dirichlet expansions*,
  arXiv:2012.15271 (2020) (source licensed under CC BY 4.0).
-/
public noncomputable section
open Filter Topology ContinuousMap TauCeti
open scoped AbstractMeasure BigOperators

/-! ### 1. Reconstructing and separating measures on `ℤ_[p]` by residue balls -/
namespace AbstractMeasure
section CompatibleMeasures
variable {p : ℕ} [hp : Fact p.Prime]

private def toMultFinsupp {n : ℕ} (c : ZMod (p ^ n) → ℤ_[p]) :
    Multiplicative (ZMod (p ^ n)) →₀ ℤ_[p] :=
  Finsupp.equivFunOnFinite.symm (fun b : Multiplicative (ZMod (p ^ n)) ↦ c b.toAdd)

private lemma toMultFinsupp_apply {n : ℕ} (c : ZMod (p ^ n) → ℤ_[p])
    (b : Multiplicative (ZMod (p ^ n))) : toMultFinsupp c b = c b.toAdd := rfl

private lemma fiberIndicator_comp_ofAdd_symm {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) (a : ZMod (p ^ n)) :
    (fiberIndicator (R := R) ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a).comp
        (Homeomorph.ofAdd (X := ℤ_[p])).symm.toContinuousMap =
      fiberIndicator ((FiniteQuotientTower.padicTower p).q n).toContinuousMap
        (Multiplicative.ofAdd a) := by
  classical
  ext x; simp only [comp_apply, fiberIndicator_apply, coe_mk, Homeomorph.coe_toContinuousMap,
    Homeomorph.ofAdd_symm_apply]
  have hiff : PadicInt.toZModPow n x.toAdd = a ↔
      (FiniteQuotientTower.padicTower p).q n x = Multiplicative.ofAdd a := by
    simp only [← Multiplicative.toAdd.injective.eq_iff, FiniteQuotientTower.padicTower_q_apply,
      toAdd_ofAdd]
  by_cases h1 : PadicInt.toZModPow n x.toAdd = a
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

private lemma sum_range_pow_eq_sum_zmod {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ a ∈ Finset.range (p ^ n), g a = ∑ a : ZMod (p ^ n), g a.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact Finset.sum_bij (fun a _ ↦ (a : ZMod (p ^ n))) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ h₁ _ h₂ e ↦ by have hv := congrArg ZMod.val e; rwa [ZMod.val_natCast_of_lt
      (Finset.mem_range.mp h₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp h₂)] at hv)
    (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩)
    (fun a ha ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)])

/-- Step-by-step finite additivity implies general refinement compatibility on `ZMod (p ^ n)`. -/
theorem compatible_of_step {R : Type*} [AddCommMonoid R] (c : ∀ n : ℕ, ZMod (p ^ n) → R)
    (hstep : ∀ (n : ℕ) (a : ZMod (p ^ n)), ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a), c (n + 1) b = c n a) :
    ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a), c n b = c m a := by
  intro m n h a; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp only [Nat.add_zero]; rw [show Finset.univ.filter (fun b : ZMod (p ^ m) ↦
      ZMod.castHom (pow_dvd_pow p le_rfl) (ZMod (p ^ m)) b = a) = {a} by
        ext b; simp [ZMod.castHom_self], Finset.sum_singleton]
  | succ k ih =>
    have hcomp := (ZMod.castHom_comp (pow_dvd_pow p (Nat.le_add_right m k))
      (pow_dvd_pow p (Nat.le_succ (m + k)))).symm
    have hpart : Finset.univ.filter (fun d : ZMod (p ^ (m + (k + 1))) ↦ ZMod.castHom
          (pow_dvd_pow p (Nat.le_add_right m (k + 1))) (ZMod (p ^ m)) d = a) =
        (Finset.univ.filter (fun b : ZMod (p ^ (m + k)) ↦ ZMod.castHom (pow_dvd_pow p
          (Nat.le_add_right m k)) (ZMod (p ^ m)) b = a)).biUnion (fun b ↦ Finset.univ.filter
          (fun d ↦ ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + k))) (ZMod (p ^ (m + k))) d =
          b)) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hd ↦ ⟨_, by rwa [hcomp, RingHom.comp_apply] at hd, rfl⟩,
        fun ⟨b, hb, hdb⟩ ↦ by rw [hcomp, RingHom.comp_apply, hdb]; exact hb⟩
    rw [hpart, Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun d h₁ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)]
    exact (Finset.sum_congr rfl fun b _ ↦ hstep (m + k) b).trans (ih (Nat.le_add_right m k))

private lemma compatible_toMultFinsupp (c : ∀ n : ℕ, ZMod (p ^ n) → ℤ_[p])
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) : (fun n ↦ toMultFinsupp (c n)) ∈
      (FiniteQuotientTower.padicTower p).compatibleFamilies ℤ_[p] := by
  classical
  rw [FiniteQuotientTower.mem_compatibleFamilies]; intro m n h; ext a : 1
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.single_apply, toMultFinsupp_apply]; rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun x _ ↦ x.toAdd) (fun x hx ↦ ?_)
    (fun _ _ _ _ h12 ↦ Multiplicative.toAdd.injective h12)
    (fun b hb ↦ ⟨Multiplicative.ofAdd b, ?_, rfl⟩) (fun _ _ ↦ rfl)).trans (hc h a.toAdd)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hx, FiniteQuotientTower.padicTower_t_apply, ZMod.castHom_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [← Multiplicative.toAdd.injective.eq_iff, FiniteQuotientTower.padicTower_t_apply,
      toAdd_ofAdd, ← ZMod.castHom_apply (h := pow_dvd_pow p h), hb]

/-- Reconstructs a `ℤ_[p]`-valued measure on `ℤ_[p]` from a finitely additive family on balls. -/
def padicMeasureOfCompatible (c : ∀ n : ℕ, ZMod (p ^ n) → ℤ_[p])
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) : D(ℤ_[p], ℤ_[p]) :=
  arrowCongrLeft (Homeomorph.ofAdd (X := ℤ_[p])).symm
    ((towerCoordinatesEquiv (FiniteQuotientTower.padicTower p)).symm
      ⟨fun n ↦ toMultFinsupp (c n), compatible_toMultFinsupp c hc⟩)

/-- The finite projection of `padicMeasureOfCompatible` at level `n` recovers `c n`. -/
theorem finiteProjection_padicMeasureOfCompatible (c : ∀ n : ℕ, ZMod (p ^ n) → ℤ_[p])
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) (n : ℕ) (a : ZMod (p ^ n)) :
    finiteProjection ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
      (padicMeasureOfCompatible c hc) a = c n a := by
  rw [finiteProjection_apply, padicMeasureOfCompatible, arrowCongrLeft_apply,
    fiberIndicator_comp_ofAdd_symm, ← finiteProjection_apply,
    finiteProjection_towerCoordinatesEquiv_symm]; rfl

/-- Evaluating `padicMeasureOfCompatible` on the indicator of `a + p^n ℤ_p` returns `c n a`. -/
@[simp] theorem padicMeasureOfCompatible_fiberIndicator (c : ∀ n : ℕ, ZMod (p ^ n) → ℤ_[p])
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) (n : ℕ) (a : ZMod (p ^ n)) :
    padicMeasureOfCompatible c hc
      (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) = c n a := by
  rw [← finiteProjection_apply, finiteProjection_padicMeasureOfCompatible]

/-- Two measures on `ℤ_[p]` with values in a Hausdorff topological commutative ring are equal if
they agree on the indicator functions of all residue balls `a + p ^ n ℤ_p`. -/
theorem padicMeasure_ext_fiberIndicator {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] {μ ν : D(ℤ_[p], R)}
    (h : ∀ (n : ℕ) (a : ZMod (p ^ n)),
      μ (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) =
      ν (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a)) : μ = ν := by
  apply (arrowCongrLeft (Homeomorph.ofAdd (X := ℤ_[p]))).injective
  refine towerCoordinates_injective (FiniteQuotientTower.padicTower p) ?_
  ext n a : 3; simp only [towerCoordinates_apply, finiteProjection_apply, arrowCongrLeft_apply]
  have he := congrArg (ContinuousMap.comp · (Homeomorph.ofAdd (X := ℤ_[p])).toContinuousMap)
    (fiberIndicator_comp_ofAdd_symm (R := R) (p := p) n a.toAdd)
  have hcomp : (fiberIndicator (R := R) ((FiniteQuotientTower.padicTower p).q n).toContinuousMap
      a).comp (Homeomorph.ofAdd (X := ℤ_[p])).toContinuousMap =
      fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a.toAdd := by
    have h1 : (Homeomorph.ofAdd (X := ℤ_[p])).symm.toContinuousMap.comp
        (Homeomorph.ofAdd (X := ℤ_[p])).toContinuousMap = ContinuousMap.id ℤ_[p] := by
      ext x; simp
    simpa [ContinuousMap.comp_assoc, h1, ContinuousMap.comp_id] using he.symm
  rw [hcomp, h n a.toAdd]

/-- Riemann sum approximation for a `K`-valued measure on `ℤ_[p]` of operator norm `≤ 1`. -/
theorem tendsto_sum_fiberIndicator_of_opNorm_le_one {K : Type*} [NontriviallyNormedField K]
    (ν : D(ℤ_[p], K)) (hν : ‖toCLMEquiv ν‖ ≤ 1) (f : C(ℤ_[p], K)) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) *
      ν (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
        (a : ZMod (p ^ n)))) atTop (𝓝 (ν f)) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hδ; refine ⟨N, fun n hn ↦ ?_⟩
  let g : C(ℤ_[p], K) := ∑ a : ZMod (p ^ n), f (a.val : ℤ_[p]) •
    fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a
  have hsum_eq : (∑ a ∈ Finset.range (p ^ n), f (a : ℤ_[p]) * ν (fiberIndicator
      ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ (a : ZMod (p ^ n)))) = ν g := by
    rw [sum_range_pow_eq_sum_zmod]; simp [g, smul_eq_mul]
  have hfg : ‖f - g‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]; intro x
    rw [sub_apply, show g x = f ((PadicInt.toZModPow n x).val : ℤ_[p]) by
      simp [g, smul_eq_mul], ← dist_eq_norm]
    refine (huc (a := x) (b := ((PadicInt.toZModPow n x).val : ℤ_[p])) ?_).le
    rw [dist_eq_norm, PadicInt.val_toZModPow_eq_appr]
    exact (PadicInt.norm_sub_appr_le_of_le x hn).trans_lt hN
  rw [hsum_eq, dist_comm, dist_eq_norm, ← map_sub, ← coe_toCLMEquiv]
  exact ((toCLMEquiv ν).le_of_opNorm_le_of_le hν hfg).trans_lt (by linarith)
end CompatibleMeasures
end AbstractMeasure

/-! ### 2. Bernoulli distributions $E_k$ on clopen balls and locally constant functions -/
namespace PadicInt
section BernoulliDistribution
/-- The Bernoulli distribution $E_k(a + p^n \mathbb{Z}_p) = p^{n(k-1)} B_k(\{a\}_{p^n} / p^n)$. -/
def bernoulliDist (p : ℕ) (k n : ℕ) (a : ZMod (p ^ n)) : ℚ :=
  (p : ℚ) ^ ((n : ℤ) * ((k : ℤ) - 1)) * (Polynomial.bernoulli k).eval ((a.val : ℚ) / (p ^ n : ℕ))

/-- Definitional unfolding of `PadicInt.bernoulliDist`. -/
theorem bernoulliDist_def (p : ℕ) (k n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliDist p k n a = (p : ℚ) ^ ((n : ℤ) * ((k : ℤ) - 1)) *
      (Polynomial.bernoulli k).eval ((a.val : ℚ) / (p ^ n : ℕ)) := by rw [bernoulliDist]

@[simp, grind =] theorem bernoulliDist_zero_level (p : ℕ) (k : ℕ)
    (a : ZMod (p ^ 0)) : bernoulliDist p k 0 a = _root_.bernoulli k := by
  have ha : a.val = 0 := by
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim a 0, ZMod.val_zero]
  rw [bernoulliDist_def, ha]; simp

@[simp, grind =] theorem bernoulliDist_zero (p : ℕ) (n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliDist p 0 n a = (p ^ n : ℚ)⁻¹ := by simp [bernoulliDist_def, zpow_neg]

/-- Evaluation of `PadicInt.bernoulliDist` at $k = 1$. -/
theorem bernoulliDist_one (p : ℕ) (n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliDist p 1 n a = (a.val : ℚ) / (p ^ n : ℕ) - 1 / 2 := by
  simp [bernoulliDist_def, one_div]

/-- Compatibility of `PadicInt.bernoulliDist` with `PadicInt.toZModPow` and `PadicInt.appr`. -/
theorem bernoulliDist_toZModPow (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℤ_[p]) :
    bernoulliDist p k n (toZModPow n x) = (p : ℚ) ^ ((n : ℤ) * ((k : ℤ) - 1)) *
      (Polynomial.bernoulli k).eval ((x.appr n : ℚ) / (p ^ n : ℕ)) := by
  rw [bernoulliDist_def, val_toZModPow_eq_appr]

/-- Step-by-step finite additivity of `PadicInt.bernoulliDist` via Raabe's formula. -/
theorem sum_bernoulliDist_succ (p : ℕ) [hp : Fact p.Prime] (k n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
      bernoulliDist p k (n + 1) b = bernoulliDist p k n a := by
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have ha_lt : a.val < p ^ n := by have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩; exact ZMod.val_lt a
  have hlt_q (q : ℕ) (hq : q < p) : a.val + p ^ n * q < p ^ (n + 1) := by
    calc a.val + p ^ n * q < p ^ n + p ^ n * q := by omega
      _ = p ^ n * (q + 1) := by ring
      _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hq
      _ = p ^ (n + 1) := by rw [pow_succ]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hbij : ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
        bernoulliDist p k (n + 1) b = ∑ q ∈ Finset.range p, bernoulliDist p k (n + 1)
        ((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))) := by
    symm; refine Finset.sum_bij (fun q _ ↦ ((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
          zero_mul, add_zero]⟩)
      (fun q₁ h₁ q₂ h₂ e ↦ Nat.eq_of_mul_eq_mul_left hpn_pos (by
        have hv := congrArg ZMod.val e; rw [ZMod.val_natCast_of_lt (hlt_q q₁
          (Finset.mem_range.mp h₁)), ZMod.val_natCast_of_lt (hlt_q q₂
          (Finset.mem_range.mp h₂))] at hv; omega))
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hb_lt : b.val < p ^ n * p := by
          have : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp.out.pos (n + 1)).ne'⟩
          simpa only [pow_succ] using ZMod.val_lt b
        have hb' : (b.val : ZMod (p ^ n)) = a := by
          conv_lhs => rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
            (ZMod (p ^ n))), ZMod.natCast_zmod_val]
          exact hb
        refine ⟨b.val / p ^ n, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb_lt), ?_⟩
        rw [← congrArg ZMod.val hb', ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val])
      (fun _ _ ↦ rfl)
  have hsum_congr : ∑ q ∈ Finset.range p, (Polynomial.bernoulli k).eval
      ((((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))).val : ℚ) / (p ^ (n + 1) : ℕ)) =
      ∑ q ∈ Finset.range p, (Polynomial.bernoulli k).eval
        ((a.val : ℚ) / (p ^ (n + 1) : ℕ) + (q : ℚ) / p) :=
    Finset.sum_congr rfl fun q hq ↦ congrArg (Polynomial.bernoulli k).eval (by
      rw [ZMod.val_natCast_of_lt (hlt_q q (Finset.mem_range.mp hq))]
      push_cast; rw [pow_succ]; field_simp [hp0, (pow_ne_zero n hp0)])
  rw [hbij]; simp_rw [bernoulliDist_def]; rw [← Finset.mul_sum, hsum_congr,
    Polynomial.bernoulli_eval_raabe k p hp.out.pos, show (p : ℚ) * ((a.val : ℚ) /
      (p ^ (n + 1) : ℕ)) = (a.val : ℚ) / (p ^ n : ℕ) by
      push_cast; rw [pow_succ]; field_simp [hp0], ← mul_assoc, ← zpow_add₀ hp0]
  congr 2; push_cast; ring

/-- General refinement finite additivity of `PadicInt.bernoulliDist` for `m ≤ n`. -/
theorem sum_bernoulliDist_of_le (p : ℕ) [Fact p.Prime] (k : ℕ) {m n : ℕ} (h : m ≤ n)
    (a : ZMod (p ^ m)) : ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      bernoulliDist p k n b = bernoulliDist p k m a :=
  AbstractMeasure.compatible_of_step (bernoulliDist p k) (sum_bernoulliDist_succ p k) h a

private lemma exists_level_locallyConstant {p : ℕ} [Fact p.Prime] (φ : LocallyConstant ℤ_[p] ℚ) :
    ∃ N : ℕ, ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y := by
  have hopen : IsOpen {q : ℤ_[p] × ℤ_[p] | φ q.1 = φ q.2} := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨x, y⟩ (hxy : φ x = φ y)
    exact ⟨(φ ⁻¹' {φ x}) ×ˢ (φ ⁻¹' {φ y}), fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ hu.trans (hxy.trans hv.symm),
      (φ.isLocallyConstant.isOpen_fiber _).prod (φ.isLocallyConstant.isOpen_fiber _), ⟨rfl, rfl⟩⟩
  let K : Set (ℤ_[p] × ℤ_[p]) := {q : ℤ_[p] × ℤ_[p] | φ q.1 ≠ φ q.2}
  rcases K.eq_empty_or_nonempty with hK | hK
  · exact ⟨0, fun x y _ ↦ not_not.mp fun hne ↦ Set.notMem_empty (x, y) (hK ▸ hne)⟩
  · obtain ⟨q, hqK, hqmin⟩ := hopen.isClosed_compl.isCompact.exists_isMinOn hK
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
    obtain ⟨N, hN⟩ := exists_pow_neg_lt p (norm_pos_iff.mpr
      (sub_ne_zero.mpr fun h ↦ hqK (congrArg φ h)))
    refine ⟨N, fun x y hxy ↦ not_not.mp fun hne ↦ ?_⟩
    have hle : ((norm ∘ (Prod.fst - Prod.snd)) q) ≤ ((norm ∘ (Prod.fst - Prod.snd)) (x, y)) :=
      hqmin (Set.mem_ofPred.mpr hne)
    dsimp only [Function.comp_apply, Pi.sub_apply] at hle
    have hnorm : ‖x - y‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := (norm_le_pow_iff_mem_span_pow (x - y) N).mpr
      (by rw [← ker_toZModPow, RingHom.mem_ker, map_sub, hxy, sub_self])
    linarith [hnorm.trans_lt hN]

private lemma sum_compatible_eq_of_le {p : ℕ} [Fact p.Prime] (c : ∀ n : ℕ, ZMod (p ^ n) → ℚ)
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) (η : LocallyConstant ℤ_[p] ℚ) {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ x y : ℤ_[p], toZModPow m x = toZModPow m y → η x = η y) :
    ∑ b : ZMod (p ^ n), η (b.val : ℤ_[p]) * c n b =
      ∑ a : ZMod (p ^ m), η (a.val : ℤ_[p]) * c m a := by
  classical
  have hpart : (Finset.univ : Finset (ZMod (p ^ n))) = Finset.univ.biUnion fun a : ZMod (p ^ m) ↦
      Finset.univ.filter fun b : ZMod (p ^ n) ↦
        ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = a := by
    ext b; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨_, rfl⟩
  rw [hpart, Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun b h₁ h₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact hne (h₁.symm.trans h₂)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∀ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
      ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = a),
      η (b.val : ℤ_[p]) * c n b = η (a.val : ℤ_[p]) * c n b := fun b hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hcast : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = (b.val : ZMod (p ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b, map_natCast]
    have hmod : toZModPow m (b.val : ℤ_[p]) = toZModPow m (a.val : ℤ_[p]) := by
      simp only [map_natCast, ← hcast, hb, ZMod.natCast_zmod_val]
    rw [hm _ _ hmod]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hc hmn a]

private def distOfCompatible {p : ℕ} [Fact p.Prime] (c : ∀ n : ℕ, ZMod (p ^ n) → ℚ)
    (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)), ∑ b ∈ Finset.univ.filter
      (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      c n b = c m a) : LocallyConstant ℤ_[p] ℚ →ₗ[ℚ] ℚ where
  toFun φ := ∑ a : ZMod (p ^ (exists_level_locallyConstant φ).choose), φ (a.val : ℤ_[p]) * c _ a
  map_add' φ ψ := by
    let N₁ := (exists_level_locallyConstant φ).choose
    let N₂ := (exists_level_locallyConstant ψ).choose
    have hN₁ := (exists_level_locallyConstant φ).choose_spec
    have hN₂ := (exists_level_locallyConstant ψ).choose_spec
    have hφψ : ∀ x y : ℤ_[p], toZModPow (max N₁ N₂) x = toZModPow (max N₁ N₂) y →
        (φ + ψ) x = (φ + ψ) y := fun x y hxy ↦ by
      have h1 : toZModPow N₁ x = toZModPow N₁ y := by rw [← cast_toZModPow N₁ _
        (le_max_left N₁ N₂), ← cast_toZModPow N₁ _ (le_max_left N₁ N₂), hxy]
      have h2 : toZModPow N₂ x = toZModPow N₂ y := by rw [← cast_toZModPow N₂ _
        (le_max_right N₁ N₂), ← cast_toZModPow N₂ _ (le_max_right N₁ N₂), hxy]
      simp [hN₁ x y h1, hN₂ x y h2]
    have hsum : ∑ a : ZMod (p ^ (max N₁ N₂)), (φ + ψ) (a.val : ℤ_[p]) * c (max N₁ N₂) a =
        (∑ a : ZMod (p ^ (max N₁ N₂)), φ (a.val : ℤ_[p]) * c (max N₁ N₂) a) +
          ∑ a : ZMod (p ^ (max N₁ N₂)), ψ (a.val : ℤ_[p]) * c (max N₁ N₂) a := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
    rw [← sum_compatible_eq_of_le c hc (φ + ψ) (le_max_left _ (max N₁ N₂))
        (exists_level_locallyConstant (φ + ψ)).choose_spec, sum_compatible_eq_of_le c hc (φ + ψ)
        (le_max_right _ (max N₁ N₂)) hφψ, hsum, sum_compatible_eq_of_le c hc φ
        (le_max_left N₁ N₂) hN₁, sum_compatible_eq_of_le c hc ψ (le_max_right N₁ N₂) hN₂]
  map_smul' q φ := by
    let N₁ := (exists_level_locallyConstant (q • φ)).choose
    let N₂ := (exists_level_locallyConstant φ).choose
    rw [← sum_compatible_eq_of_le c hc (q • φ) (le_max_left N₁ N₂) (exists_level_locallyConstant
        (q • φ)).choose_spec, ← sum_compatible_eq_of_le c hc φ (le_max_right N₁ N₂)
        (exists_level_locallyConstant φ).choose_spec]
    simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]

private lemma distOfCompatible_residueIndicator {p : ℕ} [Fact p.Prime]
    (c : ∀ n : ℕ, ZMod (p ^ n) → ℚ) (hc : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)),
      ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
        ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a), c n b = c m a)
    (n : ℕ) (a : ZMod (p ^ n)) :
    distOfCompatible c hc (LocallyConstant.charFn ℚ (residueClopen n a).isClopen) = c n a := by
  classical
  let φ := LocallyConstant.charFn ℚ (residueClopen n a).isClopen
  let N₀ := (exists_level_locallyConstant φ).choose
  change (∑ b : ZMod (p ^ N₀), φ (b.val : ℤ_[p]) * c N₀ b) = c n a
  rw [← sum_compatible_eq_of_le c hc φ (le_max_left N₀ n)
      (exists_level_locallyConstant φ).choose_spec,
    sum_compatible_eq_of_le c hc φ (le_max_right N₀ n) fun x y hxy ↦ by
      simp only [φ, LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply,
        SetLike.mem_coe, mem_residueClopen, hxy],
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hba ↦ by
      rw [(LocallyConstant.charFn_eq_zero ℚ _ (residueClopen n a).isClopen).mpr
        (by simp [mem_residueClopen, hba]), zero_mul],
    (LocallyConstant.charFn_eq_one ℚ _ (residueClopen n a).isClopen).mpr
      (by simp [mem_residueClopen]), one_mul]

/-- The $k$-th Bernoulli distribution $E_k$ on `LocallyConstant ℤ_[p] ℚ`. -/
def bernoulliDistribution (p : ℕ) [Fact p.Prime] (k : ℕ) : LocallyConstant ℤ_[p] ℚ →ₗ[ℚ] ℚ :=
  distOfCompatible (bernoulliDist p k) (fun _ _ h a ↦ sum_bernoulliDist_of_le p k h a)

/-- Evaluating `PadicInt.bernoulliDistribution` on the indicator of `a + p^n ℤ_p`. -/
@[simp] theorem bernoulliDistribution_residueIndicator (p : ℕ) [Fact p.Prime] (k n : ℕ)
    (a : ZMod (p ^ n)) :
    bernoulliDistribution p k (LocallyConstant.charFn ℚ (residueClopen n a).isClopen) =
      bernoulliDist p k n a :=
  distOfCompatible_residueIndicator (bernoulliDist p k)
    (fun _ _ h a ↦ sum_bernoulliDist_of_le p k h a) n a
end BernoulliDistribution

/-! ### 3. Regularized Bernoulli distributions $E_{k, c}$ -/
section RegularizedBernoulliDistribution
/-- Promotes an integer `c` with `¬ (p : ℤ) ∣ c` to a `p`-adic unit `ℤ_[p]ˣ`. -/
def intUnit {p : ℕ} [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) : ℤ_[p]ˣ :=
  (isUnit_intCast_iff.mpr hc).unit

@[simp, grind =] theorem val_intUnit {p : ℕ} [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ((intUnit hc : ℤ_[p]ˣ) : ℤ_[p]) = c := IsUnit.unit_spec _

/-- The regularized Bernoulli distribution $E_{k, c}(a + p^n \mathbb{Z}_p) =
E_k(a + p^n \mathbb{Z}_p) - c^k E_k(\{a / c\}_{p^n} + p^n \mathbb{Z}_p)$. -/
def bernoulliRegDist (p : ℕ) (k : ℕ) (c : ℤ) (n : ℕ) (a : ZMod (p ^ n)) : ℚ :=
  bernoulliDist p k n a - (c : ℚ) ^ k * bernoulliDist p k n (Ring.inverse (c : ZMod (p ^ n)) * a)

/-- Definitional unfolding of `PadicInt.bernoulliRegDist`. -/
theorem bernoulliRegDist_def (p : ℕ) (k : ℕ) (c : ℤ) (n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliRegDist p k c n a = bernoulliDist p k n a -
      (c : ℚ) ^ k * bernoulliDist p k n (Ring.inverse (c : ZMod (p ^ n)) * a) := by
  rw [bernoulliRegDist]

@[simp, grind =] theorem bernoulliRegDist_zero (p : ℕ) (c : ℤ) (n : ℕ)
    (a : ZMod (p ^ n)) : bernoulliRegDist p 0 c n a = 0 := by simp [bernoulliRegDist_def]

@[simp, grind =] theorem bernoulliRegDist_zero_level (p : ℕ) (k : ℕ) (c : ℤ)
    (a : ZMod (p ^ 0)) : bernoulliRegDist p k c 0 a = (1 - (c : ℚ) ^ k) * _root_.bernoulli k := by
  rw [bernoulliRegDist_def, bernoulliDist_zero_level, bernoulliDist_zero_level]; ring

/-- Explicit formula for `PadicInt.bernoulliRegDist` at $k = 1$. -/
theorem bernoulliRegDist_one (p : ℕ) (c : ℤ) (n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliRegDist p 1 c n a = ((a.val : ℚ) -
      (c : ℚ) * ((Ring.inverse (c : ZMod (p ^ n)) * a).val : ℚ)) / (p ^ n : ℕ) +
      ((c : ℚ) - 1) / 2 := by
  rw [bernoulliRegDist_def, pow_one, bernoulliDist_one, bernoulliDist_one]; ring

private lemma zmod_castHom_ring_inverse {p : ℕ} [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {m n : ℕ} (hmn : m ≤ n) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (Ring.inverse (c : ZMod (p ^ n))) =
      Ring.inverse (c : ZMod (p ^ m)) := by
  let un : (ZMod (p ^ n))ˣ := unitsToZModPow n (intUnit hc)
  let um : (ZMod (p ^ m))ˣ := unitsToZModPow m (intUnit hc)
  have hun : (un : ZMod (p ^ n)) = (c : ZMod (p ^ n)) := by simp [un, coe_unitsToZModPow_apply]
  have hum : (um : ZMod (p ^ m)) = (c : ZMod (p ^ m)) := by simp [um, coe_unitsToZModPow_apply]
  rw [← hun, ← hum, Ring.inverse_unit, Ring.inverse_unit]
  exact congrArg Units.val (show ZMod.unitsMap (pow_dvd_pow p hmn) un⁻¹ = um⁻¹ by
    rw [map_inv, unitsMap_unitsToZModPow])

/-- Step-by-step finite additivity of `PadicInt.bernoulliRegDist` when `¬ (p : ℤ) ∣ c`. -/
theorem sum_bernoulliRegDist_succ (p : ℕ) [Fact p.Prime] (k : ℕ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (n : ℕ) (a : ZMod (p ^ n)) : ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
      bernoulliRegDist p k c (n + 1) b = bernoulliRegDist p k c n a := by
  simp only [bernoulliRegDist_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_bernoulliDist_succ p k n a]; congr 2
  let u : (ZMod (p ^ (n + 1)))ˣ := unitsToZModPow (n + 1) (intUnit hc)
  have hu : (u : ZMod (p ^ (n + 1))) = (c : ZMod (p ^ (n + 1))) := by
    simp [u, coe_unitsToZModPow_apply]
  rw [show ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
        bernoulliDist p k (n + 1) (Ring.inverse (c : ZMod (p ^ (n + 1))) * b) =
      ∑ d ∈ Finset.univ.filter (fun d : ZMod (p ^ (n + 1)) ↦
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) d =
          Ring.inverse (c : ZMod (p ^ n)) * a), bernoulliDist p k (n + 1) d from
    Finset.sum_bij (fun b _ ↦ Ring.inverse (c : ZMod (p ^ (n + 1))) * b)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [map_mul, zmod_castHom_ring_inverse hc (Nat.le_succ n), hb]⟩)
      (fun _ _ _ _ h12 ↦ by
        rw [← hu, Ring.inverse_unit] at h12
        simpa [← mul_assoc] using congrArg ((u : ZMod (p ^ (n + 1))) * ·) h12)
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        refine ⟨(c : ZMod (p ^ (n + 1))) * d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_mul, map_intCast, hd, ← mul_assoc]
          have hu_n : (unitsToZModPow n (intUnit hc) : ZMod (p ^ n)) = (c : ZMod (p ^ n)) := by
            simp [coe_unitsToZModPow_apply]
          rw [show (c : ZMod (p ^ n)) * Ring.inverse (c : ZMod (p ^ n)) = 1 by
            rw [← hu_n, Ring.inverse_unit, Units.mul_inv], one_mul]
        · rw [← hu, Ring.inverse_unit, ← mul_assoc, Units.inv_mul, one_mul])
      (fun _ _ ↦ rfl), sum_bernoulliDist_succ]

/-- General refinement finite additivity of `PadicInt.bernoulliRegDist` for `m ≤ n`. -/
theorem sum_bernoulliRegDist_of_le (p : ℕ) [Fact p.Prime] (k : ℕ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {m n : ℕ} (h : m ≤ n) (a : ZMod (p ^ m)) : ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      bernoulliRegDist p k c n b = bernoulliRegDist p k c m a :=
  AbstractMeasure.compatible_of_step (bernoulliRegDist p k c)
    (sum_bernoulliRegDist_succ p k hc) h a

/-- The regularized Bernoulli distribution $E_{k, c}$ on `LocallyConstant ℤ_[p] ℚ`. -/
def bernoulliRegDistribution (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    LocallyConstant ℤ_[p] ℚ →ₗ[ℚ] ℚ :=
  distOfCompatible (bernoulliRegDist p k c) (fun _ _ h a ↦ sum_bernoulliRegDist_of_le p k hc h a)

/-- Evaluating `PadicInt.bernoulliRegDistribution` on the indicator of `a + p^n ℤ_p`. -/
@[simp] theorem bernoulliRegDistribution_residueIndicator (p : ℕ) [Fact p.Prime] (k : ℕ) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) (n : ℕ) (a : ZMod (p ^ n)) :
    bernoulliRegDistribution p k c hc (LocallyConstant.charFn ℚ (residueClopen n a).isClopen) =
      bernoulliRegDist p k c n a :=
  distOfCompatible_residueIndicator (bernoulliRegDist p k c)
    (fun _ _ h a ↦ sum_bernoulliRegDist_of_le p k hc h a) n a
end RegularizedBernoulliDistribution

/-! ### 4. $p$-integrality, Kummer-type congruence, and `AbstractMeasure` realizations -/
section RegularizedMeasures
private lemma norm_sub_le_max' {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_two_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  rw [show (2 : ℚ_[p]) = ((2 : ℤ_[p]) : ℚ_[p]) from rfl, PadicInt.norm_coe]
  exact isUnit_iff.mp (isUnit_two (p := p) hp2)

private lemma norm_mul_le_one {E : Type*} [NormedRing E] {a b : E} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le a b).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

private lemma norm_nat_pow_le_one {p : ℕ} [Fact p.Prime] (m k : ℕ) :
    ‖(m : ℚ_[p]) ^ k‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] m)

private lemma mod_mul_inverse_dvd {p : ℕ} [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (n : ℕ) (a : ZMod (p ^ n)) : ∃ m : ℤ,
    (c : ℤ) * ((Ring.inverse (c : ZMod (p ^ n)) * a).val : ℤ) - (a.val : ℤ) =
      m * (p ^ n : ℕ) := by
  have hmod : (((c : ℤ) * ((Ring.inverse (c : ZMod (p ^ n)) * a).val : ℤ) -
      (a.val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
    let u : (ZMod (p ^ n))ˣ := unitsToZModPow n (intUnit hc)
    have hu : (u : ZMod (p ^ n)) = (c : ZMod (p ^ n)) := by simp [u, coe_unitsToZModPow_apply]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hu, Ring.inverse_unit, ← mul_assoc, Units.mul_inv, one_mul, sub_self]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod; exact ⟨m, by rw [hm, mul_comm]⟩

private lemma norm_p_mul_bernoulli_le_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) :
    ‖(p : ℚ_[p]) * (_root_.bernoulli j : ℚ_[p])‖ ≤ 1 := by
  rcases j with _ | _ | j
  · rw [_root_.bernoulli_zero, Rat.cast_one, mul_one, Padic.norm_p]
    exact inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)
  · rw [_root_.bernoulli_one, Rat.cast_neg, Rat.cast_inv, Rat.cast_ofNat, mul_neg, norm_neg,
      norm_mul, norm_inv, norm_two_padic hp2, inv_one, mul_one, Padic.norm_p]
    exact inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)
  · rcases Nat.even_or_odd (j + 2) with ⟨r, hr⟩ | hodd
    · rw [hr, ← two_mul]; obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen r
      have hrat : (p : ℚ) * _root_.bernoulli (2 * r) = (p : ℚ) * z -
          ∑ q ∈ Finset.range (2 * r + 2) with q.Prime ∧ (q - 1) ∣ 2 * r, (p : ℚ) / q := by
        rw [show _root_.bernoulli (2 * r) = z - ∑ q ∈ Finset.range (2 * r + 2) with
            q.Prime ∧ (q - 1) ∣ 2 * r, (1 : ℚ) / q by linarith [hz], mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hpadic := congrArg (Rat.castHom ℚ_[p]) hrat
      simp only [map_mul, map_sub, map_sum, map_div₀, map_natCast, map_intCast, Rat.coe_castHom]
        at hpadic
      rw [hpadic]; refine (norm_sub_le_max' _ _).trans (max_le (norm_mul_le_one
        (IsUltrametricDist.norm_natCast_le_one ℚ_[p] p) (Padic.norm_int_le_one z))
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq ↦ ?_))
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      by_cases hqp_eq : q = p
      · subst hqp_eq; rw [div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero), norm_one]
      · have hq1 : ‖(q : ℚ_[p])‖ = 1 := by
          rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
          exact PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hqp).mpr
            (Ne.symm hqp_eq))
        rw [norm_div, hq1, div_one]; exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] p
    · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, mul_zero, norm_zero]
      exact zero_le_one

private lemma norm_bernoulliRegDist_one_le_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (n : ℕ) (a : ZMod (p ^ n)) :
    ‖(bernoulliRegDist p 1 c n a : ℚ_[p])‖ ≤ 1 := by
  rw [bernoulliRegDist_one]; obtain ⟨m, hm⟩ := mod_mul_inverse_dvd hc n a
  have hp0 : ((p ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)
  have hfrac : ((a.val : ℚ) - (c : ℚ) * ((Ring.inverse (c : ZMod (p ^ n)) * a).val : ℚ)) /
      (p ^ n : ℕ) = -(m : ℚ) := by
    rw [div_eq_iff hp0]; have hm' := congrArg (Int.cast : ℤ → ℚ) hm
    push_cast at hm' ⊢; linear_combination -hm'
  rw [hfrac]; push_cast
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (by rw [norm_neg]; exact Padic.norm_int_le_one m) ?_)
  rw [norm_div, norm_two_padic hp2, div_one]
  exact (norm_sub_le_max' _ _).trans (max_le (Padic.norm_int_le_one c) (by simp))

private lemma int_pow_sub_linear_eq {A m P : ℤ} (r : ℕ) : ∃ R : ℤ,
    (A + m * P) ^ (r + 1) = A ^ (r + 1) + ((r + 1 : ℕ) : ℤ) * A ^ r * m * P + P ^ 2 * R := by
  cases r with
  | zero => exact ⟨0, by ring⟩
  | succ s =>
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      show s + 2 - (s + 1) = 1 by omega, pow_one, Nat.choose_succ_self_right]
    obtain ⟨R, hR⟩ : P ^ 2 ∣ ∑ i ∈ Finset.range (s + 1), A ^ i * (m * P) ^ (s + 2 - i) *
        ↑((s + 2).choose i) := Finset.dvd_sum fun i hi ↦ by
      have hi_lt : i < s + 1 := Finset.mem_range.mp hi
      rw [show s + 2 - i = (s - i) + 2 by omega, mul_pow, pow_add]
      exact Dvd.intro (A ^ i * (m ^ (s - i + 2) * P ^ (s - i)) * ↑((s + 2).choose i)) (by ring)
    exact ⟨R, by rw [hR]; push_cast; ring⟩

private lemma bernoulliDist_succ_eval {p : ℕ} [hp : Fact p.Prime] (r n x : ℕ) :
    bernoulliDist p (r + 1) n (x : ZMod (p ^ n)) = ((x % p ^ n : ℕ) : ℚ) ^ (r + 1) / (p ^ n : ℕ) -
      ((r + 1 : ℕ) : ℚ) / 2 * ((x % p ^ n : ℕ) : ℚ) ^ r + ∑ j ∈ Finset.range r, (p : ℚ) ^
      (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) * _root_.bernoulli (j + 2) *
      ((x % p ^ n : ℕ) : ℚ) ^ (r - 1 - j) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set y : ℚ := ((x % p ^ n : ℕ) : ℚ)
  have heval : (Polynomial.bernoulli (r + 1)).eval (y / (p ^ n : ℕ)) = (y / (p ^ n : ℕ)) ^ (r + 1) -
      ((r + 1 : ℕ) : ℚ) / 2 * (y / (p ^ n : ℕ)) ^ r + ∑ j ∈ Finset.range r,
      (((r + 1).choose (j + 2) : ℚ) * _root_.bernoulli (j + 2)) *
        (y / (p ^ n : ℕ)) ^ (r - 1 - j) := by
    rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [Polynomial.eval_monomial, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      _root_.bernoulli_zero, one_mul, Nat.add_sub_add_right]
    rw [show _root_.bernoulli (0 + 1) * ↑((r + 1).choose (0 + 1)) * (y / (p ^ n : ℕ)) ^ r =
        -(((r + 1 : ℕ) : ℚ) / 2 * (y / (p ^ n : ℕ)) ^ r) by
      rw [zero_add, _root_.bernoulli_one, Nat.choose_one_right]; ring,
      Finset.sum_congr rfl fun j _ ↦ by rw [show j + 1 + 1 = j + 2 by omega,
        show r - (j + 1) = r - 1 - j by omega, mul_comm (_root_.bernoulli (j + 2)) _]]; ring
  have h1 : (p : ℚ) ^ (n * r) * (y / (p ^ n : ℕ)) ^ (r + 1) = y ^ (r + 1) / (p ^ n : ℕ) := by
    push_cast; rw [div_pow, ← pow_mul, show n * (r + 1) = n * r + n by ring, pow_add]
    field_simp [hpQ]; ring
  have h2 : (p : ℚ) ^ (n * r) * (((r + 1 : ℕ) : ℚ) / 2 * (y / (p ^ n : ℕ)) ^ r) =
      ((r + 1 : ℕ) : ℚ) / 2 * y ^ r := by push_cast; rw [div_pow, ← pow_mul]; field_simp [hpQ]
  have h3 : ∑ j ∈ Finset.range r, (p : ℚ) ^ (n * r) * (((r + 1).choose (j + 2) : ℚ) *
      _root_.bernoulli (j + 2) * (y / (p ^ n : ℕ)) ^ (r - 1 - j)) = ∑ j ∈ Finset.range r,
      (p : ℚ) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) * _root_.bernoulli (j + 2) *
        y ^ (r - 1 - j) := Finset.sum_congr rfl fun j hj ↦ by
    have hjr : j < r := Finset.mem_range.mp hj
    have hexp : n * r = n * (j + 1) + n * (r - 1 - j) := by
      have : r = (j + 1) + (r - 1 - j) := by omega
      conv_lhs => rw [this, Nat.mul_add]
    push_cast; rw [div_pow, ← pow_mul, hexp, pow_add]; field_simp [hpQ]
  rw [bernoulliDist_def, ZMod.val_natCast, show ((x % p ^ n : ℕ) : ℚ) = y from rfl, heval,
    show (p : ℚ) ^ ((n : ℤ) * (((r + 1 : ℕ) : ℤ) - 1)) = (p : ℚ) ^ (n * r) by
      rw [← zpow_natCast (p : ℚ) (n * r)]; congr 1; push_cast; ring,
    mul_add, mul_sub, Finset.mul_sum, h1, h2, h3]

private lemma norm_bernoulliRegDist_tail_term_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {r n a b : ℕ} {mZ : ℤ} (hn1 : 1 ≤ n)
    (hB : (c : ℤ) * b = a + mZ * (p ^ n : ℕ)) (j : ℕ) :
    ‖(((p : ℚ) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) * _root_.bernoulli (j + 2) *
      ((a : ℚ) ^ (r - 1 - j) - (c : ℚ) ^ (j + 2) * ((c : ℚ) * b) ^ (r - 1 - j)) : ℚ) :
        ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [show (a : ℚ) ^ (r - 1 - j) - (c : ℚ) ^ (j + 2) * ((c : ℚ) * b) ^ (r - 1 - j) =
      (1 - (c : ℚ) ^ (j + 2)) * (a : ℚ) ^ (r - 1 - j) - (c : ℚ) ^ (j + 2) *
        (((c : ℚ) * b) ^ (r - 1 - j) - (a : ℚ) ^ (r - 1 - j)) by ring, mul_sub]
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast,
    Rat.cast_one]
  refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
  · have hj2 : (j : ℚ_[p]) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
    have hA_eq : (p : ℚ_[p]) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ_[p]) *
          (_root_.bernoulli (j + 2) : ℚ_[p]) *
          ((1 - (c : ℚ_[p]) ^ (j + 2)) * (a : ℚ_[p]) ^ (r - 1 - j)) =
        (p : ℚ_[p]) ^ (n * (j + 1)) * (((r + 1).choose (j + 2) : ℚ_[p]) *
          ((j + 2 : ℕ) : ℚ_[p]) * (a : ℚ_[p]) ^ (r - 1 - j)) *
          ((1 - ((intUnit hc : ℤ_[p]) : ℚ_[p]) ^ (j + 2)) *
            (_root_.bernoulli (j + 2) : ℚ_[p]) / (j + 2)) := by
      push_cast [val_intUnit hc]; field_simp [hj2]
    rw [hA_eq, norm_mul, norm_mul]
    have hp_pow : ‖(p : ℚ_[p]) ^ (n * (j + 1))‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le)
        (neg_le_neg (mod_cast Nat.le_mul_of_pos_right n (Nat.succ_pos j)))
    have hmid := norm_mul_le_one (norm_mul_le_one (IsUltrametricDist.norm_natCast_le_one ℚ_[p]
      ((r + 1).choose (j + 2))) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] (j + 2)))
      (norm_nat_pow_le_one a (r - 1 - j))
    have hdiv : ‖(1 - ((intUnit hc : ℤ_[p]) : ℚ_[p]) ^ (j + 2)) *
        (_root_.bernoulli (j + 2) : ℚ_[p]) / ((j : ℚ_[p]) + 2)‖ ≤ 1 := by
      have h0 := AbstractMeasure.norm_one_sub_pow_mul_bernoulli_div_le_one (intUnit hc) (j + 1)
      have h2 : ((j + 1 : ℕ) : ℚ_[p]) + 1 = (j : ℚ_[p]) + 2 := by push_cast; ring
      rwa [show (j + 1 : ℕ) + 1 = j + 2 from rfl, h2] at h0
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hdiv).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hmid).trans hp_pow)
  · obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, ((c : ℤ) * b) ^ (r - 1 - j) - (a : ℤ) ^ (r - 1 - j) =
        (p ^ n : ℕ) * Q := dvd_trans ⟨mZ, by linarith [hB]⟩ (sub_dvd_pow_sub_pow _ _ _)
    have hexp1 : n * (j + 1) = (n * (j + 1) - 1) + 1 := by
      have : 1 ≤ n * (j + 1) := Nat.mul_pos hn1 (Nat.succ_pos j); omega
    have hQ' : (((c : ℚ_[p]) * b) ^ (r - 1 - j) - (a : ℚ_[p]) ^ (r - 1 - j)) =
        (p : ℚ_[p]) ^ n * Q := by
      have := congrArg (Int.cast : ℤ → ℚ_[p]) hQ; push_cast at this; exact this
    have hB_eq2 : (p : ℚ_[p]) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ_[p]) *
          (_root_.bernoulli (j + 2) : ℚ_[p]) * ((c : ℚ_[p]) ^ (j + 2) * ((p : ℚ_[p]) ^ n * Q)) =
        (p : ℚ_[p]) ^ n * ((p : ℚ_[p]) ^ (n * (j + 1) - 1) *
          ((p : ℚ_[p]) * (_root_.bernoulli (j + 2) : ℚ_[p]))) *
          (((r + 1).choose (j + 2) : ℚ_[p]) * (c : ℚ_[p]) ^ (j + 2) * Q) := by
      conv_lhs => rw [hexp1, pow_succ]
      ring
    rw [hQ', hB_eq2, norm_mul, norm_mul]
    have hp_n : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    have hpow_c : ‖(c : ℚ_[p]) ^ (j + 2)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Padic.norm_int_le_one c)
    have hmid1 := norm_mul_le_one (norm_nat_pow_le_one p (n * (j + 1) - 1))
      (norm_p_mul_bernoulli_le_one hp2 (j + 2))
    have hmid2 := norm_mul_le_one (norm_mul_le_one (IsUltrametricDist.norm_natCast_le_one ℚ_[p]
      ((r + 1).choose (j + 2))) hpow_c) (Padic.norm_int_le_one Q)
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmid2).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hmid1).trans hp_n.le)

/-- Kummer-type congruence for `PadicInt.bernoulliRegDist` at odd primes `p ≠ 2`:
$E_{k, c}(a + p^n \mathbb{Z}_p) \equiv k a^{k-1} E_{1, c}(a + p^n \mathbb{Z}_p) \pmod{p^n}$. -/
theorem norm_bernoulliRegDist_sub_mul_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (k n : ℕ) (a : ZMod (p ^ n)) :
    ‖(bernoulliRegDist p k c n a : ℚ_[p]) -
      (k : ℚ_[p]) * (a.val : ℚ_[p]) ^ (k - 1) * (bernoulliRegDist p 1 c n a : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  rcases k with _ | r; · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, neg_zero, _root_.zpow_zero, bernoulliRegDist_zero_level,
      Nat.add_sub_cancel]
    have ha0 : a.val = 0 := by
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [Subsingleton.elim a 0, ZMod.val_zero]
    rw [ha0, Nat.cast_zero]
    have hr_ne : ((r + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hnorm_lhs : ‖(((1 - (c : ℚ) ^ (r + 1)) * _root_.bernoulli (r + 1) : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [show (((1 - (c : ℚ) ^ (r + 1)) * _root_.bernoulli (r + 1) : ℚ) : ℚ_[p]) =
          ((r + 1 : ℕ) : ℚ_[p]) * ((1 - ((intUnit hc : ℤ_[p]) : ℚ_[p]) ^ (r + 1)) *
            (_root_.bernoulli (r + 1) : ℚ_[p]) / (r + 1)) by
        push_cast [val_intUnit hc]; field_simp [hr_ne]]
      exact norm_mul_le_one (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)
        (AbstractMeasure.norm_one_sub_pow_mul_bernoulli_div_le_one (intUnit hc) r)
    exact (norm_sub_le_max' _ _).trans (max_le hnorm_lhs (norm_mul_le_one
      (norm_mul_le_one (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)
        (by rcases eq_or_ne r 0 with rfl | hr <;> simp [zero_pow, *]))
      (by simpa [bernoulliRegDist_zero_level] using norm_bernoulliRegDist_one_le_one hp2 hc 0 a)))
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set b := (Ring.inverse (c : ZMod (p ^ n)) * a).val
    obtain ⟨m, hm⟩ := mod_mul_inverse_dvd hc n a
    have hB_eq : (c : ℤ) * b = a.val + m * (p ^ n : ℕ) := by linarith [hm]
    have hpnQ : ((p ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)
    have hR1 : bernoulliRegDist p 1 c n a = -m + ((c : ℚ) - 1) / 2 := by
      rw [bernoulliRegDist_one, show ((a.val : ℚ) - c * b) / (p ^ n : ℕ) = -m by
        rw [div_eq_iff hpnQ]; have hm' := congrArg (Int.cast : ℤ → ℚ) hB_eq; push_cast at hm' ⊢
        linear_combination -hm']
    have ha_e := bernoulliDist_succ_eval (p := p) r n a.val
    rw [ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (by
      have : NeZero (p ^ n) := ⟨(pow_pos hp.out.pos n).ne'⟩; exact ZMod.val_lt a)] at ha_e
    have hb_e := bernoulliDist_succ_eval (p := p) r n b
    rw [ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (by
      have : NeZero (p ^ n) := ⟨(pow_pos hp.out.pos n).ne'⟩; exact ZMod.val_lt _)] at hb_e
    let T : ℚ := ∑ j ∈ Finset.range r, (p : ℚ) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) *
      _root_.bernoulli (j + 2) * ((a.val : ℚ) ^ (r - 1 - j) -
        (c : ℚ) ^ (j + 2) * ((c : ℚ) * b) ^ (r - 1 - j))
    let A : ℚ := a.val; let CB : ℚ := (c : ℚ) * b
    let L01 : ℚ := (A ^ (r + 1) - CB ^ (r + 1)) / (p ^ n : ℕ) +
      ((r + 1 : ℕ) : ℚ) * (-1 / 2) * (A ^ r - c * CB ^ r)
    have hsplit : bernoulliRegDist p (r + 1) c n a = L01 + T := by
      rw [bernoulliRegDist_def, ha_e, hb_e, mul_add, mul_sub, Finset.mul_sum]
      have htail : ∑ j ∈ Finset.range r, (p : ℚ) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) *
              _root_.bernoulli (j + 2) * A ^ (r - 1 - j) - ∑ j ∈ Finset.range r, (c : ℚ) ^ (r + 1) *
              ((p : ℚ) ^ (n * (j + 1)) * ((r + 1).choose (j + 2) : ℚ) * _root_.bernoulli (j + 2) *
                (b : ℚ) ^ (r - 1 - j)) = T := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have hc_eq : (c : ℚ) ^ (r + 1) * (b : ℚ) ^ (r - 1 - j) =
            (c : ℚ) ^ (j + 2) * CB ^ (r - 1 - j) := by
          simp only [CB, mul_pow, ← mul_assoc, ← pow_add, show j + 2 + (r - 1 - j) = r + 1 by omega]
        rw [← hc_eq]; ring
      have hmain : A ^ (r + 1) / (p ^ n : ℕ) - ((r + 1 : ℕ) : ℚ) / 2 * A ^ r -
          ((c : ℚ) ^ (r + 1) * ((b : ℚ) ^ (r + 1) / (p ^ n : ℕ)) -
            (c : ℚ) ^ (r + 1) * (((r + 1 : ℕ) : ℚ) / 2 * (b : ℚ) ^ r)) = L01 := by
        dsimp only [L01]; rw [show CB ^ (r + 1) = (c : ℚ) ^ (r + 1) * (b : ℚ) ^ (r + 1) from
          mul_pow _ _ _, show CB ^ r = (c : ℚ) ^ r * (b : ℚ) ^ r from mul_pow _ _ _]; ring
      linear_combination htail + hmain
    obtain ⟨R₀, hR₀⟩ := int_pow_sub_linear_eq (A := (a.val : ℤ)) (m := m) (P := (p ^ n : ℕ)) r
    rw [← hB_eq] at hR₀
    obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℤ, ((c : ℤ) * b) ^ r - (a.val : ℤ) ^ r = (p ^ n : ℕ) * R₁ :=
      dvd_trans ⟨m, by linarith [hB_eq]⟩ (sub_dvd_pow_sub_pow _ _ _)
    let E01 : ℚ := ((p ^ n : ℕ) : ℚ) * (-(R₀ : ℚ) + ((r + 1 : ℕ) : ℚ) * c * R₁ / 2)
    have h01 : L01 - ((r + 1 : ℕ) : ℚ) * A ^ r * bernoulliRegDist p 1 c n a = E01 := by
      have hq0 : (A ^ (r + 1) - CB ^ (r + 1)) / (p ^ n : ℕ) = -((r + 1 : ℕ) : ℚ) * A ^ r * m -
          ((p ^ n : ℕ) : ℚ) * R₀ := by
        rw [div_eq_iff hpnQ]; have := congrArg (Int.cast : ℤ → ℚ) hR₀
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
        linear_combination -this
      have hq1 : CB ^ r = A ^ r + ((p ^ n : ℕ) : ℚ) * R₁ := by
        have := congrArg (Int.cast : ℤ → ℚ) hR₁
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
        linear_combination this
      dsimp only [L01, E01]; rw [hq0, hq1, hR1]; ring
    have hnorm01 : ‖(E01 : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      dsimp only [E01]; push_cast
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      refine mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          (by rw [norm_neg]; exact Padic.norm_int_le_one R₀) ?_))
      rw [norm_div, norm_two_padic hp2, div_one]
      have hr1 : ‖((r : ℚ_[p]) + 1)‖ ≤ 1 := by
        simpa only [← Nat.cast_succ] using IsUltrametricDist.norm_natCast_le_one ℚ_[p] (r + 1)
      exact norm_mul_le_one (norm_mul_le_one hr1 (Padic.norm_int_le_one c))
        (Padic.norm_int_le_one R₁)
    have hdiff_eq : (bernoulliRegDist p (r + 1) c n a : ℚ_[p]) -
          ((r + 1 : ℕ) : ℚ_[p]) * (a.val : ℚ_[p]) ^ r * (bernoulliRegDist p 1 c n a : ℚ_[p]) =
        (E01 : ℚ_[p]) + T := by
      have hq := congrArg (Rat.castHom ℚ_[p]) (by rw [hsplit]; linear_combination h01 :
        bernoulliRegDist p (r + 1) c n a - ((r + 1 : ℕ) : ℚ) * A ^ r * bernoulliRegDist p 1 c n a =
          E01 + T)
      simpa only [A, Rat.coe_castHom, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_natCast] using hq
    rw [Nat.add_sub_cancel, hdiff_eq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hnorm01 ?_)
    simp only [T, Rat.cast_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (by positivity) _)
      fun j _ ↦ norm_bernoulliRegDist_tail_term_le hp2 hc hn1 hB_eq j

/-- $p$-integrality of `PadicInt.bernoulliRegDist`: `‖(bernoulliRegDist p k c n a : ℚ_[p])‖ ≤ 1`. -/
theorem norm_bernoulliRegDist_le_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (k n : ℕ) (a : ZMod (p ^ n)) :
    ‖(bernoulliRegDist p k c n a : ℚ_[p])‖ ≤ 1 := by
  have hpn : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (mod_cast hp.out.one_lt.le) (by omega)
  have h2 := norm_mul_le_one (norm_mul_le_one (IsUltrametricDist.norm_natCast_le_one ℚ_[p] k)
    (norm_nat_pow_le_one a.val (k - 1))) (norm_bernoulliRegDist_one_le_one hp2 hc n a)
  rw [← sub_add_cancel (bernoulliRegDist p k c n a : ℚ_[p])
    ((k : ℚ_[p]) * (a.val : ℚ_[p]) ^ (k - 1) * (bernoulliRegDist p 1 c n a : ℚ_[p]))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_bernoulliRegDist_sub_mul_le hp2 hc k n a).trans hpn) h2)

private lemma compatible_lift_bernoulliRegDist {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℕ) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) ⦃m n : ℕ⦄ (h : m ≤ n) (a : ZMod (p ^ m)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      Padic.lift (bernoulliRegDist p k c n b : ℚ_[p]) (norm_bernoulliRegDist_le_one hp2 hc k n b) =
      Padic.lift (bernoulliRegDist p k c m a : ℚ_[p])
        (norm_bernoulliRegDist_le_one hp2 hc k m a) := by
  apply PadicInt.coe_inj.mp; rw [PadicInt.coe_sum]
  have hq := congrArg (Rat.castHom ℚ_[p]) (sum_bernoulliRegDist_of_le p k hc h a)
  simpa only [map_sum, Rat.coe_castHom, PadicInt.coe_lift] using hq

/-- The integral regularized Bernoulli measure $E_{k, c} \in D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
def bernoulliRegMeasure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) : D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.padicMeasureOfCompatible
    (fun n a ↦ Padic.lift (bernoulliRegDist p k c n a : ℚ_[p])
      (norm_bernoulliRegDist_le_one hp2 hc k n a))
    (fun _ _ h a ↦ compatible_lift_bernoulliRegDist hp2 k hc h a)

/-- The `ℚ_[p]`-valued extension of `PadicInt.bernoulliRegMeasure`. -/
def bernoulliRegMeasureQ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) : D(ℤ_[p], ℚ_[p]) :=
  AbstractMeasure.extendCoefficients Coe.ringHom norm_coe_ringHom_le_one
    (bernoulliRegMeasure p hp2 k c hc)

/-- Definitional unfolding of `PadicInt.bernoulliRegMeasureQ`. -/
theorem bernoulliRegMeasureQ_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) : bernoulliRegMeasureQ p hp2 k c hc = AbstractMeasure.extendCoefficients
      Coe.ringHom norm_coe_ringHom_le_one (bernoulliRegMeasure p hp2 k c hc) := by
  rw [bernoulliRegMeasureQ]

@[simp] theorem bernoulliRegMeasure_fiberIndicator (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (n : ℕ) (a : ZMod (p ^ n)) : bernoulliRegMeasure p hp2 k c hc
      (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) = Padic.lift
      (bernoulliRegDist p k c n a : ℚ_[p]) (norm_bernoulliRegDist_le_one hp2 hc k n a) := by
  rw [bernoulliRegMeasure, AbstractMeasure.padicMeasureOfCompatible_fiberIndicator]

/-- Coercion to `ℚ_[p]` of `PadicInt.bernoulliRegMeasure` on a residue-ball indicator. -/
theorem coe_bernoulliRegMeasure_fiberIndicator (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (n : ℕ) (a : ZMod (p ^ n)) : (bernoulliRegMeasure p hp2 k c hc
      (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) : ℚ_[p]) =
      (bernoulliRegDist p k c n a : ℚ_[p]) := by simp

@[simp] theorem bernoulliRegMeasureQ_fiberIndicator (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (n : ℕ) (a : ZMod (p ^ n)) : bernoulliRegMeasureQ p hp2 k c hc
      (fiberIndicator ⟨toZModPow n, continuous_toZModPow n⟩ a) =
      (bernoulliRegDist p k c n a : ℚ_[p]) := by
  rw [bernoulliRegMeasureQ_def, ← AbstractMeasure.finiteProjection_apply,
    AbstractMeasure.finiteProjection_extendCoefficients, Finsupp.mapRange_apply,
    AbstractMeasure.finiteProjection_apply, bernoulliRegMeasure_fiberIndicator]; simp

@[simp] theorem bernoulliRegMeasure_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) : bernoulliRegMeasure p hp2 0 c hc = 0 := by
  refine AbstractMeasure.padicMeasure_ext_fiberIndicator fun n a ↦ PadicInt.coe_inj.mp ?_
  change (bernoulliRegMeasure p hp2 0 c hc _ : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p])
  rw [bernoulliRegMeasure_fiberIndicator, PadicInt.coe_lift, bernoulliRegDist_zero, Rat.cast_zero,
    PadicInt.coe_zero]

/-- Weighting identity $E_{k, c} = k x^{k - 1} E_{1, c}$ in `D(ℤ_[p], ℤ_[p])` for `1 ≤ k`. -/
theorem bernoulliRegMeasure_eq_weight {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (_hk : 1 ≤ k) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    bernoulliRegMeasure p hp2 k c hc =
      AbstractMeasure.weight ((k : ℤ_[p]) • ContinuousMap.id ℤ_[p] ^ (k - 1))
        (bernoulliRegMeasure p hp2 1 c hc) := by
  refine AbstractMeasure.padicMeasure_ext_fiberIndicator fun m a ↦ PadicInt.coe_inj.mp ?_
  let qn (n : ℕ) : C(ℤ_[p], ZMod (p ^ n)) := ⟨toZModPow n, continuous_toZModPow n⟩
  let g : C(ℤ_[p], ℤ_[p]) :=
    ((k : ℤ_[p]) • ContinuousMap.id ℤ_[p] ^ (k - 1)) * fiberIndicator (qn m) a
  let gQ : C(ℤ_[p], ℚ_[p]) :=
    (⟨Coe.ringHom, isEmbedding_coe_ringHom.continuous⟩ : C(ℤ_[p], ℚ_[p])).comp g
  let μQ := bernoulliRegMeasureQ p hp2 1 c hc
  have hrhs_eq : ((AbstractMeasure.weight ((k : ℤ_[p]) • ContinuousMap.id ℤ_[p] ^ (k - 1))
      (bernoulliRegMeasure p hp2 1 c hc) (fiberIndicator (qn m) a) : ℤ_[p]) : ℚ_[p]) = μQ gQ := by
    rw [AbstractMeasure.weight_apply]; dsimp only [μQ]
    rw [bernoulliRegMeasureQ_def, AbstractMeasure.extendCoefficients_apply_comp _ _ _
      isEmbedding_coe_ringHom.continuous g]; rfl
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∑ b ∈ Finset.range (p ^ n), gQ (b : ℤ_[p]) *
      μQ (fiberIndicator (qn n) (b : ZMod (p ^ n)))) atTop
      (𝓝 (bernoulliRegDist p k c m a : ℚ_[p])) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_pow_neg_lt p hε
    refine ⟨max m N, fun n hn ↦ ?_⟩
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hNn : N ≤ n := le_trans (le_max_right _ _) hn
    have hsum_filt : (∑ b ∈ Finset.range (p ^ n), gQ (b : ℤ_[p]) *
        μQ (fiberIndicator (qn n) (b : ZMod (p ^ n)))) = ∑ b ∈ Finset.univ.filter
        (fun b : ZMod (p ^ n) ↦ ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = a),
        (k : ℚ_[p]) * (b.val : ℚ_[p]) ^ (k - 1) * (bernoulliRegDist p 1 c n b : ℚ_[p]) := by
      classical
      dsimp only [μQ, qn]; simp_rw [bernoulliRegMeasureQ_fiberIndicator]
      rw [AbstractMeasure.sum_range_pow_eq_sum_zmod]; simp_rw [ZMod.natCast_zmod_val]
      have hterm : (∑ x : ZMod (p ^ n), gQ (x.val : ℤ_[p]) * (bernoulliRegDist p 1 c n x : ℚ_[p])) =
          ∑ x : ZMod (p ^ n), if ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) x = a then
            (k : ℚ_[p]) * (x.val : ℚ_[p]) ^ (k - 1) * (bernoulliRegDist p 1 c n x : ℚ_[p])
            else 0 := Finset.sum_congr rfl fun b _ ↦ by
        have hcast : toZModPow m (b.val : ℤ_[p]) = ZMod.castHom (pow_dvd_pow p hmn)
            (ZMod (p ^ m)) b := by
          rw [map_natCast]; conv_rhs => rw [← ZMod.natCast_zmod_val b, map_natCast]
        simp only [gQ, g, ContinuousMap.coe_comp, Function.comp_apply, Coe.ringHom_apply,
          mul_apply, smul_apply, pow_apply,
          ContinuousMap.id_apply, smul_eq_mul, fiberIndicator_apply, coe_mk, qn, hcast]
        by_cases hb : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = a
        · simp only [hb, ↓reduceIte, mul_one]; push_cast; rfl
        · simp only [hb, ↓reduceIte, mul_zero, PadicInt.coe_zero, zero_mul]
      rw [hterm, ← Finset.sum_filter]
    have hconst_lhs : (bernoulliRegDist p k c m a : ℚ_[p]) =
        ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
            ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) b = a),
          (bernoulliRegDist p k c n b : ℚ_[p]) := by
      have hq := congrArg (Rat.castHom ℚ_[p]) (sum_bernoulliRegDist_of_le p k hc hmn a)
      simpa only [map_sum, Rat.coe_castHom] using hq.symm
    rw [hsum_filt, dist_comm, dist_eq_norm, hconst_lhs, ← Finset.sum_sub_distrib]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (by positivity) _)
      fun b _ ↦ norm_bernoulliRegDist_sub_mul_le hp2 hc k n b).trans_lt
      ((zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega)).trans_lt hN)
  rw [coe_bernoulliRegMeasure_fiberIndicator, hrhs_eq]
  exact tendsto_nhds_unique hlhs_lim (AbstractMeasure.tendsto_sum_fiberIndicator_of_opNorm_le_one μQ
    (AbstractMeasure.norm_toCLMEquiv_extendCoefficients_le _ _ _) gQ)

/-- Ordinary moments of `PadicInt.bernoulliRegMeasure p hp2 1 c hc` equal
`(1 - c^(k+1)) B_{k+1} / (k+1)`. -/
theorem bernoulliRegMeasure_one_ordinaryMoment {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (k : ℕ) :
    (bernoulliRegMeasure p hp2 1 c hc (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - (c : ℚ_[p]) ^ (k + 1)) * (_root_.bernoulli (k + 1) : ℚ_[p]) / (k + 1) := by
  have h1 : (1 : C(ℤ_[p], ℤ_[p])) = fiberIndicator ⟨toZModPow 0, continuous_toZModPow 0⟩
      (0 : ZMod (p ^ 0)) := by
    ext x; have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [one_apply, fiberIndicator_apply, coe_mk, ite_eq_left (Subsingleton.elim _ _)]
  have hw := congrArg (fun μ : D(ℤ_[p], ℤ_[p]) ↦ (μ 1 : ℚ_[p]))
    (bernoulliRegMeasure_eq_weight hp2 (Nat.succ_pos k) c hc)
  rw [h1, coe_bernoulliRegMeasure_fiberIndicator, bernoulliRegDist_zero_level] at hw
  simp only [← h1, AbstractMeasure.weight_apply, mul_one, map_smul, smul_eq_mul, coe_mul,
    coe_natCast, Nat.succ_sub_one, Nat.succ_eq_add_one] at hw; push_cast at hw
  rw [eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k), mul_comm _ ((k : ℚ_[p]) + 1)]
  exact hw.symm

/-- Identification of `PadicInt.bernoulliRegMeasure p hp2 1 c hc` with Mazur's regularized
Bernoulli measure `AbstractMeasure.mazurBernoulliMeasure (PadicInt.intUnit hc)`. -/
theorem bernoulliRegMeasure_one_eq_mazur {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    bernoulliRegMeasure p hp2 1 c hc = AbstractMeasure.mazurBernoulliMeasure (intUnit hc) := by
  apply sub_eq_zero.mp; apply AbstractMeasure.injective_amiceTransform
  have heval (f : C(ℤ_[p], ℤ_[p])) : ((bernoulliRegMeasure p hp2 1 c hc -
      AbstractMeasure.mazurBernoulliMeasure (intUnit hc)) f : ℚ_[p]) =
      (bernoulliRegMeasure p hp2 1 c hc f : ℚ_[p]) -
        (AbstractMeasure.mazurBernoulliMeasure (intUnit hc) f : ℚ_[p]) := rfl
  have hzero_mass : (bernoulliRegMeasure p hp2 1 c hc -
      AbstractMeasure.mazurBernoulliMeasure (intUnit hc)) 1 = 0 := by
    apply PadicInt.coe_inj.mp; rw [heval, PadicInt.coe_zero, sub_eq_zero,
      AbstractMeasure.coe_mazurBernoulliMeasure_one, val_intUnit, coe_intCast]
    have h0 := bernoulliRegMeasure_one_ordinaryMoment hp2 c hc 0
    simp only [pow_zero] at h0; change (bernoulliRegMeasure p hp2 1 c hc 1 : ℚ_[p]) = _ at h0
    rw [h0]; norm_num; ring
  have hmom : ∀ k, 0 < k →
      (bernoulliRegMeasure p hp2 1 c hc - AbstractMeasure.mazurBernoulliMeasure (intUnit hc))
        ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], ℤ_[p])) ^ k) = 0 := fun k _ ↦ by
    apply PadicInt.coe_inj.mp; rw [heval, PadicInt.coe_zero, sub_eq_zero, smul_eq_mul, mul_one,
      bernoulliRegMeasure_one_ordinaryMoment, AbstractMeasure.mazurBernoulliMeasure_ordinaryMoment,
      val_intUnit, coe_intCast]
  rw [map_zero, (AbstractMeasure.amiceTransform_eq_C_iff _).mpr hmom, hzero_mass, map_zero]
end RegularizedMeasures

/-! ### 5. Volkenborn--Mazur integration-by-parts and the trivial-character value -/
section VolkenbornMazurIntegration
/-- **Volkenborn--Mazur integration-by-parts theorem**: for `p ≠ 2`, `¬ (p : ℤ) ∣ c`, and every
$F \in C^1(\mathbb{Z}_p, \mathbb{Q}_p)$,
$\int_{\mathbb{Z}_p} F'(x)\,dE_{1, c}(x) = \int_{\mathbb{Z}_p} (F(x) - F(c x))\,dx$. -/
theorem integral_padicDeriv_bernoulliRegMeasure_eq_volkenbornIntegral {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) {F : ℤ_[p] → ℚ_[p]} (hF : ContDiffOne F) :
    bernoulliRegMeasureQ p hp2 1 c hc ⟨padicDeriv F, hF.continuous_padicDeriv⟩ =
      volkenbornIntegral F - volkenbornIntegral (fun x ↦ F ((c : ℤ_[p]) * x)) := by
  let dF : C(ℤ_[p], ℚ_[p]) := ⟨padicDeriv F, hF.continuous_padicDeriv⟩
  let qn (n : ℕ) : C(ℤ_[p], ZMod (p ^ n)) := ⟨toZModPow n, continuous_toZModPow n⟩
  let μQ := bernoulliRegMeasureQ p hp2 1 c hc
  let Fc : ℤ_[p] → ℚ_[p] := fun x ↦ F ((c : ℤ_[p]) * x)
  let b (n a : ℕ) : ℕ := (Ring.inverse (c : ZMod (p ^ n)) * (a : ZMod (p ^ n))).val
  have hlim_lhs := AbstractMeasure.tendsto_sum_fiberIndicator_of_opNorm_le_one μQ
    (AbstractMeasure.norm_toCLMEquiv_extendCoefficients_le _ _ _) dF
  have hFc : ContDiffOne Fc := by simpa only [Fc, zero_add] using hF.comp_affine 0 (c : ℤ_[p])
  have hlim_rhs := Filter.Tendsto.congr (fun n ↦ volkenbornSum_sub F Fc n)
    (hF.hasVolkenbornIntegral.sub hFc.hasVolkenbornIntegral)
  have hlim_c0 : Tendsto (fun n : ℕ ↦ (((c : ℚ_[p]) - 1) / 2) *
      ∑ a ∈ Finset.range (p ^ n), padicDeriv F (a : ℤ_[p])) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (((c : ℚ_[p]) - 1) / 2) *
      ∑ a ∈ Finset.range (p ^ n), dF (a : ℤ_[p])) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_sum_range_pow_zero dF).const_mul (((c : ℚ_[p]) - 1) / 2)
  let err (n a : ℕ) : ℚ_[p] := (((a : ℚ_[p]) - c * b n a) / (p : ℚ_[p]) ^ n) *
    (hF.quotient ((a : ℤ_[p]), (a : ℤ_[p])) - hF.quotient ((a : ℤ_[p]), (c : ℤ_[p]) * b n a))
  have hlim_err : Tendsto (fun n : ℕ ↦ ∑ a ∈ Finset.range (p ^ n), err n a) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hF.quotient.continuous) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_pow_neg_lt p hδ; refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun a ha ↦ ?_
      ).trans_lt (half_lt_self hε)
    obtain ⟨m, hm⟩ := mod_mul_inverse_dvd hc n (a : ZMod (p ^ n))
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)] at hm
    have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hcoeff : ((a : ℚ_[p]) - c * b n a) / (p : ℚ_[p]) ^ n = -m := by
      rw [div_eq_iff hp0]; have hm' := congrArg (Int.cast : ℤ → ℚ_[p]) hm
      push_cast at hm'; linear_combination -hm'
    have hsub : (a : ℤ_[p]) - (c : ℤ_[p]) * b n a = -m * (p : ℤ_[p]) ^ n := by
      have hm' := congrArg (Int.cast : ℤ → ℤ_[p]) hm; push_cast at hm'; linear_combination -hm'
    dsimp only [err]; rw [norm_mul, hcoeff, norm_neg]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one m)).trans (huc ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, hsub, norm_mul, norm_neg,
      norm_p_pow]
    exact (mul_le_of_le_one_left (zpow_nonneg (by positivity) _) (norm_le_one _)).trans_lt
      ((zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega)).trans_lt hN)
  have hdiff_eq (n : ℕ) : (∑ a ∈ Finset.range (p ^ n), dF (a : ℤ_[p]) *
      μQ (fiberIndicator (qn n) (a : ZMod (p ^ n)))) - (volkenbornSum F n - volkenbornSum Fc n) =
      (((c : ℚ_[p]) - 1) / 2) * ∑ a ∈ Finset.range (p ^ n), padicDeriv F (a : ℤ_[p]) +
        ∑ a ∈ Finset.range (p ^ n), err n a := by
    let u : (ZMod (p ^ n))ˣ := unitsToZModPow n (intUnit hc)
    have hu : (u : ZMod (p ^ n)) = (c : ZMod (p ^ n)) := by simp [u, coe_unitsToZModPow_apply]
    have hbij : ∑ j ∈ Finset.range (p ^ n), Fc (j : ℤ_[p]) =
        ∑ a ∈ Finset.range (p ^ n), F ((c : ℤ_[p]) * b n a) := by
      symm; have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      exact Finset.sum_bij (fun a _ ↦ b n a) (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
        (fun a₁ ha₁ a₂ ha₂ h12 ↦ by
          have ha_eq := congrArg ((u : ZMod (p ^ n)) * ·)
            (by simpa only [← hu, Ring.inverse_unit] using ZMod.val_injective (p ^ n) h12)
          simp only [← mul_assoc, Units.mul_inv, one_mul] at ha_eq
          have hv := congrArg ZMod.val ha_eq
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)] at hv)
        (fun j hj ↦ ⟨((u : ZMod (p ^ n)) * j).val, Finset.mem_range.mpr (ZMod.val_lt _), by
          simp only [b, ZMod.natCast_zmod_val, ← hu, Ring.inverse_unit, ← mul_assoc, Units.inv_mul,
            one_mul, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]⟩)
        (fun _ _ ↦ rfl)
    have hs_eq : (∑ a ∈ Finset.range (p ^ n), dF (a : ℤ_[p]) *
          μQ (fiberIndicator (qn n) (a : ZMod (p ^ n)))) =
        (((c : ℚ_[p]) - 1) / 2) * ∑ a ∈ Finset.range (p ^ n), padicDeriv F (a : ℤ_[p]) +
          ∑ a ∈ Finset.range (p ^ n), padicDeriv F (a : ℤ_[p]) *
            (((a : ℚ_[p]) - c * b n a) / (p : ℚ_[p]) ^ n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      dsimp only [μQ, qn]; rw [bernoulliRegMeasureQ_fiberIndicator, bernoulliRegDist_one,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
      simp only [dF, ContinuousMap.coe_mk, b]; push_cast; ring
    rw [volkenbornSum_def, volkenbornSum_def, hbij, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum, hs_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [err]; rw [hF.sub_eq_smul_quotient, smul_eq_mul, hF.quotient_diag]; push_cast; ring
  have hdiff_lim := (hlim_c0.add hlim_err).congr (fun n ↦ (hdiff_eq n).symm)
  rw [add_zero] at hdiff_lim
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_lhs.sub hlim_rhs) hdiff_lim)

private def logUnitQuot (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℚ_[p] :=
  @ite ℚ_[p] ((p : ℤ_[p]) ∣ x) (Classical.propDecidable _) 0
    (((p : ℚ_[p]) - 1)⁻¹ * Padic.padicLogOneAdd ((x : ℚ_[p]) ^ (p - 1) - 1))

private lemma norm_pow_sub_one_le_inv_of_not_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : ¬ (p : ℤ_[p]) ∣ x) : ‖(x : ℚ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ x ^ (p - 1) - 1 := by
    rw [pow_one, ← toZMod_eq_zero_iff_dvd, map_sub, map_pow, map_one,
      ZMod.pow_card_sub_one_eq_one (mt (toZMod_eq_zero_iff_dvd x).mp hx), sub_self]
  simpa only [← PadicInt.coe_one, ← PadicInt.coe_pow, ← PadicInt.coe_sub, PadicInt.norm_coe,
    Nat.cast_one, zpow_neg, zpow_one] using
    (norm_le_pow_iff_mem_span_pow (x ^ (p - 1) - 1) 1).mpr (Ideal.mem_span_singleton.mpr hdvd)

private lemma hasStrictPadicDerivAt_logUnitQuot {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (a : ℤ_[p]) : HasStrictPadicDerivAt (logUnitQuot p)
      (@ite ℚ_[p] ((p : ℤ_[p]) ∣ a) (Classical.propDecidable _) 0 ((a : ℚ_[p])⁻¹)) a := by
  classical
  rw [hasStrictPadicDerivAt_iff]; intro ε hε
  by_cases ha : (p : ℤ_[p]) ∣ a
  · refine ⟨1, zero_lt_one, fun x y hx hy ↦ ?_⟩
    have hball : ∀ z : ℤ_[p], ‖z - a‖ < 1 → (p : ℤ_[p]) ∣ z := by
      intro z hz; refine (norm_lt_one_iff_dvd z).mp ?_
      rw [← sub_add_cancel z a]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hz ((norm_lt_one_iff_dvd a).mpr ha))
    simp [logUnitQuot, ha, hball x hx, hball y hy, mul_nonneg hε.le (norm_nonneg _)]
  · have ha1 : ‖a‖ = 1 := isUnit_iff.mp (not_not.mp (mt not_isUnit_iff_dvd.mp ha))
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
    refine ⟨min (p : ℝ)⁻¹ ε, lt_min (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) hε,
      fun x y hx hy ↦ ?_⟩
    have hnorm1 : ∀ z : ℤ_[p], ‖z - a‖ < min (p : ℝ)⁻¹ ε → ‖z‖ = 1 := fun z hz ↦ by
      have hlt : ‖z - a‖ < 1 := hz.trans_le ((min_le_left _ _).trans hp_inv_lt.le)
      rw [← sub_add_cancel z a, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [ha1]; exact hlt.ne), ha1, max_eq_right hlt.le]
    have hx1 := hnorm1 x hx; have hy1 := hnorm1 y hy
    have hx_ndvd : ¬ (p : ℤ_[p]) ∣ x := fun h ↦ not_isUnit_iff_dvd.mpr h (isUnit_iff.mpr hx1)
    have hy_ndvd : ¬ (p : ℤ_[p]) ∣ y := fun h ↦ not_isUnit_iff_dvd.mpr h (isUnit_iff.mpr hy1)
    have hxy_sub : x - y = (x - a) - (y - a) := by abel
    have hxy_le : ‖x - y‖ ≤ (p : ℝ)⁻¹ := hxy_sub ▸ (norm_sub_le_max' _ _).trans
      (max_le (hx.le.trans (min_le_left _ _)) (hy.le.trans (min_le_left _ _)))
    have hxy_lt_eps : ‖x - y‖ < ε := hxy_sub ▸ (norm_sub_le_max' _ _).trans_lt
      (max_lt (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _)))
    have hy_ne : (y : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [PadicInt.norm_coe, hy1]; simp)
    have ha_ne : (a : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [PadicInt.norm_coe, ha1]; simp)
    set t : ℚ_[p] := ((x : ℚ_[p]) - y) / y
    have ht_norm : ‖t‖ = ‖x - y‖ := by
      rw [norm_div, ← PadicInt.coe_sub, PadicInt.norm_coe, PadicInt.norm_coe, hy1, div_one]
    have ht_inv : ‖t‖ ≤ (p : ℝ)⁻¹ := ht_norm.symm ▸ hxy_le
    have ht_le1 : ‖t‖ ≤ 1 := ht_inv.trans hp_inv_lt.le
    set u1 : ℚ_[p] := (y : ℚ_[p]) ^ (p - 1) - 1; set u2 : ℚ_[p] := (1 + t) ^ (p - 1) - 1
    have hu1 := Padic.isLogExpConvergent_of_norm_le_inv hp2
      (norm_pow_sub_one_le_inv_of_not_dvd hy_ndvd)
    have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
    have hu2_exp : u2 = ((p : ℚ_[p]) - 1) * t +
        ∑ j ∈ Finset.range (p - 2), ((p - 1).choose (j + 2) : ℚ_[p]) * t ^ (j + 2) := by
      rw [show u2 = (t + 1) ^ (p - 1) - 1 by simp only [u2, add_comm 1 t], add_pow,
        show (p - 1) + 1 = (p - 2) + 2 from by omega, Finset.sum_range_succ',
        Finset.sum_range_succ']
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
        zero_add, Nat.choose_one_right,
        show ((p - 1 : ℕ) : ℚ_[p]) = (p : ℚ_[p]) - 1 by rw [Nat.cast_sub hp.out.pos, Nat.cast_one]]
      rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
    have h1 : ‖((p : ℚ_[p]) - 1) * t‖ ≤ ‖t‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        ((norm_sub_le_max' _ _).trans (max_le (IsUltrametricDist.norm_natCast_le_one ℚ_[p] p)
          (by simp)))
    have hu2_norm : ‖u2‖ ≤ ‖t‖ := by
      rw [hu2_exp]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg t) fun j _ ↦ by
          rw [norm_mul, norm_pow, show j + 2 = 1 + (j + 1) by omega, pow_add, pow_one]
          exact (mul_le_of_le_one_left (by positivity)
            (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)).trans
            (mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg t) ht_le1))))
    have hu2 := Padic.isLogExpConvergent_of_norm_le_inv hp2 (hu2_norm.trans ht_inv)
    have hlog_sub : Padic.padicLogOneAdd ((x : ℚ_[p]) ^ (p - 1) - 1) -
        Padic.padicLogOneAdd ((y : ℚ_[p]) ^ (p - 1) - 1) = Padic.padicLogOneAdd u2 := by
      have harg : u1 + u2 + u1 * u2 = (x : ℚ_[p]) ^ (p - 1) - 1 := by
        have h1t : 1 + t = (x : ℚ_[p]) / y := by simp only [t]; field_simp [hy_ne]; ring
        calc u1 + u2 + u1 * u2 = (1 + u1) * (1 + u2) - 1 := by ring
          _ = (y : ℚ_[p]) ^ (p - 1) * ((x : ℚ_[p]) / y) ^ (p - 1) - 1 := by
            simp only [u1, u2, add_sub_cancel, h1t]
          _ = (x : ℚ_[p]) ^ (p - 1) - 1 := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hy_ne)]
      rw [← harg, Padic.padicLogOneAdd_add_mul hu1 hu2]; ring
    have hp1_norm : ‖(p : ℚ_[p]) - 1‖ = 1 := by
      have hplt : ‖(p : ℚ_[p])‖ < ‖(1 : ℚ_[p])‖ := by rw [Padic.norm_p, norm_one]; exact hp_inv_lt
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact hplt.ne), norm_neg, norm_one]
      exact max_eq_right (by rw [norm_one] at hplt; exact hplt.le)
    have hp1_ne : (p : ℚ_[p]) - 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp1_norm]; exact one_ne_zero)
    have hlog_err : ‖Padic.padicLogOneAdd u2 - ((p : ℚ_[p]) - 1) * t‖ ≤ ‖t‖ ^ 2 := by
      rw [← sub_add_sub_cancel (Padic.padicLogOneAdd u2) u2 (((p : ℚ_[p]) - 1) * t)]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((Padic.norm_padicLogOneAdd_sub_self_le hp2 (hu2_norm.trans ht_inv)).trans
          (sq_le_sq' (by linarith [norm_nonneg u2, norm_nonneg t]) hu2_norm)) ?_)
      rw [hu2_exp, add_sub_cancel_left]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _) fun j _ ↦ ?_
      rw [norm_mul, norm_pow, show j + 2 = 2 + j by omega, pow_add]
      exact (mul_le_of_le_one_left (by positivity)
        (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)).trans
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg t) ht_le1))
    have hmain1 : ‖logUnitQuot p x - logUnitQuot p y - ((x - y : ℤ_[p]) : ℚ_[p]) * (y : ℚ_[p])⁻¹‖ ≤
        ε * ‖x - y‖ := by
      simp only [logUnitQuot, hx_ndvd, hy_ndvd, ↓reduceIte, ← mul_sub, hlog_sub]
      rw [show ((p : ℚ_[p]) - 1)⁻¹ * Padic.padicLogOneAdd u2 -
          ((x - y : ℤ_[p]) : ℚ_[p]) * (y : ℚ_[p])⁻¹ =
          ((p : ℚ_[p]) - 1)⁻¹ * (Padic.padicLogOneAdd u2 - ((p : ℚ_[p]) - 1) * t) by
        rw [show ((x - y : ℤ_[p]) : ℚ_[p]) * (y : ℚ_[p])⁻¹ = t by simp [t, div_eq_mul_inv],
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hp1_ne, one_mul],
        norm_mul, norm_inv, hp1_norm, inv_one, one_mul]
      exact hlog_err.trans (by rw [ht_norm, sq, mul_comm]; exact
        mul_le_mul_of_nonneg_right hxy_lt_eps.le (norm_nonneg _))
    have hmain2 : ‖((x - y : ℤ_[p]) : ℚ_[p]) * (y : ℚ_[p])⁻¹ -
        ((x - y : ℤ_[p]) : ℚ_[p]) * (a : ℚ_[p])⁻¹‖ ≤ ε * ‖x - y‖ := by
      rw [← mul_sub, norm_mul, PadicInt.norm_coe, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show (y : ℚ_[p])⁻¹ - (a : ℚ_[p])⁻¹ =
          ((a : ℚ_[p]) - y) / ((y : ℚ_[p]) * a) by field_simp [hy_ne, ha_ne],
        norm_div, norm_mul, PadicInt.norm_coe, PadicInt.norm_coe, hy1, ha1, mul_one, div_one,
        ← PadicInt.coe_sub, PadicInt.norm_coe, norm_sub_rev]
      exact (hy.trans_le (min_le_right _ _)).le
    simp only [ha, ↓reduceIte, smul_eq_mul]
    rw [← sub_add_sub_cancel (logUnitQuot p x - logUnitQuot p y)
      (((x - y : ℤ_[p]) : ℚ_[p]) * (y : ℚ_[p])⁻¹) (((x - y : ℤ_[p]) : ℚ_[p]) * (a : ℚ_[p])⁻¹)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmain1 hmain2)

private lemma hasVolkenbornIntegral_unitIndicator (p : ℕ) [hp : Fact p.Prime] :
    HasVolkenbornIntegral
      (fun x : ℤ_[p] ↦ @ite ℚ_[p] ((p : ℤ_[p]) ∣ x) (Classical.propDecidable _) 0 1)
      (1 - (p : ℚ_[p])⁻¹) := by
  classical
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ Eq.symm ?_⟩)
  have hfilt : Finset.filter (fun k : ℕ ↦ (p : ℤ_[p]) ∣ (k : ℤ_[p])) (Finset.range (p ^ N)) =
      Finset.filter (fun k : ℕ ↦ p ∣ k) (Finset.range (p ^ N)) := by
    ext k; simp [show (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ p ∣ k by
      simpa only [pow_one] using PadicInt.pow_p_dvd_natCast_iff 1 k]
  have hbij : ∑ k ∈ Finset.range (p ^ N) with p ∣ k, (1 : ℚ_[p]) =
      ∑ _q ∈ Finset.range (p ^ (N - 1)), (1 : ℚ_[p]) := by
    symm; refine Finset.sum_bij (fun q _ ↦ p * q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        calc p * q < p * p ^ (N - 1) :=
            Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hq) hp.out.pos
          _ = p ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]), dvd_mul_right p q⟩)
      (fun _ _ _ _ h12 ↦ Nat.eq_of_mul_eq_mul_left hp.out.pos h12)
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨q, rfl⟩ := hk.2
        rw [show p ^ N = p * p ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN]] at hk
        exact ⟨q, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hk.1), rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_dvd :
      ∑ k ∈ Finset.range (p ^ N), (if (p : ℤ_[p]) ∣ (k : ℤ_[p]) then (1 : ℚ_[p]) else 0) =
        (p : ℚ_[p]) ^ (N - 1) := by
    rw [← Finset.sum_filter, hfilt, hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_pow]
  have h1 : ∑ k ∈ Finset.range (p ^ N), (if (p : ℤ_[p]) ∣ (k : ℤ_[p]) then (0 : ℚ_[p]) else 1) =
      (p : ℚ_[p]) ^ N - (p : ℚ_[p]) ^ (N - 1) := by
    simp_rw [show ∀ k : ℕ, (if (p : ℤ_[p]) ∣ (k : ℤ_[p]) then (0 : ℚ_[p]) else 1) =
        1 - (if (p : ℤ_[p]) ∣ (k : ℤ_[p]) then (1 : ℚ_[p]) else 0) from
          fun k ↦ by split_ifs <;> simp,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_pow, hsum_dvd]
  rw [volkenbornSum_def, smul_eq_mul, h1, show (p : ℚ_[p]) ^ N = (p : ℚ_[p]) *
      (p : ℚ_[p]) ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN]]
  field_simp [Nat.cast_ne_zero.mpr hp.out.ne_zero]

private lemma kubotaLeopoldtNumerator_intUnit_one_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (AbstractMeasure.kubotaLeopoldtNumerator (intUnit hc) 1 : ℚ_[p]) =
      -(1 - (p : ℚ_[p])⁻¹) * ((p : ℚ_[p]) - 1)⁻¹ *
        Padic.padicLogOneAdd (((c : ℚ_[p]) ^ (p - 1)) - 1) := by
  classical
  have hF : ContDiffOne (logUnitQuot p) := contDiffOne_iff_forall_hasStrictPadicDerivAt.mpr
    fun a ↦ ⟨_, hasStrictPadicDerivAt_logUnitQuot hp2 a⟩
  have hd : ∀ a : ℤ_[p], padicDeriv (logUnitQuot p) a =
      if (p : ℤ_[p]) ∣ a then 0 else (a : ℚ_[p])⁻¹ :=
    fun a ↦ (hasStrictPadicDerivAt_logUnitQuot hp2 a).padicDeriv
  have hlhs :
      bernoulliRegMeasureQ p hp2 1 c hc ⟨padicDeriv (logUnitQuot p), hF.continuous_padicDeriv⟩ =
        (AbstractMeasure.kubotaLeopoldtNumerator (intUnit hc) 1 : ℚ_[p]) := by
    have hcomp : (⟨padicDeriv (logUnitQuot p), hF.continuous_padicDeriv⟩ : C(ℤ_[p], ℚ_[p])) =
        (⟨Coe.ringHom, isEmbedding_coe_ringHom.continuous⟩ : C(ℤ_[p], ℚ_[p])).comp
          (AbstractMeasure.ringInverse p ℤ_[p]) := by
      ext x; simp only [coe_mk, ContinuousMap.coe_comp, Function.comp_apply, Coe.ringHom_apply,
        AbstractMeasure.ringInverse_apply, hd]
      by_cases hx : (p : ℤ_[p]) ∣ x
      · rw [ite_eq_left hx, Ring.inverse_non_unit x (not_isUnit_iff_dvd.mpr hx), map_zero, coe_zero]
      · lift x to ℤ_[p]ˣ using not_not.mp (mt not_isUnit_iff_dvd.mp hx)
        rw [ite_eq_right hx, Ring.inverse_unit, Algebra.algebraMap_self, RingHom.id_apply]
        exact (eq_inv_of_mul_eq_one_left (by
          rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one])).symm
    let ν := AbstractMeasure.inverseWeight (AbstractMeasure.mazurBernoulliMeasure (intUnit hc))
    have h1 := (AbstractMeasure.unitRestriction_eq_self_iff_restrictMultiples_eq_zero ν).mpr
      (AbstractMeasure.restrictMultiples_inverseWeight _)
    rw [hcomp, bernoulliRegMeasureQ_def, AbstractMeasure.extendCoefficients_apply_comp _ _ _
        isEmbedding_coe_ringHom.continuous, bernoulliRegMeasure_one_eq_mazur, Coe.ringHom_apply]
    congr 1
    rw [AbstractMeasure.kubotaLeopoldtNumerator_def,
      show (AbstractMeasure.restrictUnits ν) 1 = (AbstractMeasure.unitRestriction ν) 1 by
        rw [← AbstractMeasure.map_unitsVal_restrictUnits, AbstractMeasure.map_apply,
          ContinuousMap.one_comp], h1]
    dsimp only [ν]; rw [AbstractMeasure.inverseWeight_apply, mul_one]
  have hrhs_diff : ∀ x : ℤ_[p], logUnitQuot p x - logUnitQuot p ((c : ℤ_[p]) * x) =
      (-((p : ℚ_[p]) - 1)⁻¹ * Padic.padicLogOneAdd ((c : ℚ_[p]) ^ (p - 1) - 1)) *
        (if (p : ℤ_[p]) ∣ x then (0 : ℚ_[p]) else 1) := fun x ↦ by
    have hcdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) * x ↔ (p : ℤ_[p]) ∣ x := by
      rw [← val_intUnit hc]; exact Units.dvd_mul_left
    by_cases hx : (p : ℤ_[p]) ∣ x
    · simp [logUnitQuot, hx, hcdvd.mpr hx]
    · have hcx : ¬ (p : ℤ_[p]) ∣ (c : ℤ_[p]) * x := mt hcdvd.mp hx
      have hc_ndvd : ¬ (p : ℤ_[p]) ∣ (c : ℤ_[p]) := fun h ↦
        not_isUnit_iff_dvd.mpr (by rwa [val_intUnit hc]) (intUnit hc).isUnit
      have hc1 : Padic.IsLogExpConvergent ((c : ℚ_[p]) ^ (p - 1) - 1) := by
        simpa only [coe_intCast] using Padic.isLogExpConvergent_of_norm_le_inv hp2
          (norm_pow_sub_one_le_inv_of_not_dvd hc_ndvd)
      have hx1 := Padic.isLogExpConvergent_of_norm_le_inv hp2
        (norm_pow_sub_one_le_inv_of_not_dvd hx)
      have harg : ((c : ℚ_[p]) ^ (p - 1) - 1) + ((x : ℚ_[p]) ^ (p - 1) - 1) +
          ((c : ℚ_[p]) ^ (p - 1) - 1) * ((x : ℚ_[p]) ^ (p - 1) - 1) =
          (((c : ℤ_[p]) * x : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1 := by push_cast; rw [mul_pow]; ring
      simp only [logUnitQuot, hx, hcx, ↓reduceIte, mul_one]
      rw [← harg, Padic.padicLogOneAdd_add_mul hc1 hx1]; ring
  have hFc : ContDiffOne (fun x : ℤ_[p] ↦ logUnitQuot p ((c : ℤ_[p]) * x)) := by
    simpa only [zero_add] using hF.comp_affine 0 (c : ℤ_[p])
  have hvi := (hasVolkenbornIntegral_unitIndicator p).smul (-((p : ℚ_[p]) - 1)⁻¹ *
    Padic.padicLogOneAdd ((c : ℚ_[p]) ^ (p - 1) - 1))
  simp only [smul_eq_mul] at hvi
  rw [← hlhs, integral_padicDeriv_bernoulliRegMeasure_eq_volkenbornIntegral hp2 c hc hF,
    ← volkenbornIntegral_sub hF.volkenbornIntegrable hFc.volkenbornIntegrable,
    volkenbornIntegral_congr hrhs_diff, hvi.volkenbornIntegral_eq]; ring

private lemma tendsto_pow_sub_one_div_pow_padicLogOneAdd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {v : ℚ_[p]} (hv : ‖v - 1‖ ≤ (p : ℝ)⁻¹) :
    Tendsto (fun m : ℕ ↦ (v ^ (p ^ m) - 1) / (p : ℚ_[p]) ^ m) atTop
      (𝓝 (Padic.padicLogOneAdd (v - 1))) := by
  set a := v - 1
  have ha := Padic.isLogExpConvergent_of_norm_le_inv hp2 hv
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_pow_neg_lt p hε
  refine ⟨max 1 N, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hNm : N ≤ m := le_trans (le_max_right _ _) hm
  have hp_lt1 : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  have hpow_lt : ‖(p : ℚ_[p]) ^ m‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp_lt1 (by omega)
  have hsumm : Summable fun k : ℕ ↦ (Padic.oneAddPowSeries a).coeff k * ((p : ℚ_[p]) ^ m) ^ k := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ((p : ℚ_[p]) ^ m)) hpow_lt)
    rw [norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm m k, pow_mul]
    exact mul_le_of_le_one_left (by positivity) (Padic.norm_coeff_oneAddPowSeries_le_one ha k)
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have heval : v ^ (p ^ m) =
      ∑' k : ℕ, (Padic.oneAddPowSeries a).coeff k * ((p : ℚ_[p]) ^ m) ^ k := by
    rw [show v = 1 + a by simp [a], ← Padic.evalAt_oneAddPowSeries_natCast ha (p ^ m),
      PowerSeries.evalAt_def]; simp [smul_eq_mul]
  rw [← heval, Finset.sum_range_succ', Finset.sum_range_succ'] at hsplit
  simp only [Finset.sum_range_zero, zero_add, Padic.coeff_zero_oneAddPowSeries, pow_zero, mul_one,
    Padic.coeff_one_oneAddPowSeries, pow_one] at hsplit
  have hpm0 : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hsub_eq : (v ^ (p ^ m) - 1) / (p : ℚ_[p]) ^ m - Padic.padicLogOneAdd a =
      ∑' j : ℕ, (Padic.oneAddPowSeries a).coeff (j + 2) * ((p : ℚ_[p]) ^ m) ^ (j + 1) := by
    have htsum_mul : (∑' j : ℕ, (Padic.oneAddPowSeries a).coeff (j + 2) *
        ((p : ℚ_[p]) ^ m) ^ (j + 2)) = (p : ℚ_[p]) ^ m * ∑' j : ℕ,
        (Padic.oneAddPowSeries a).coeff (j + 2) * ((p : ℚ_[p]) ^ m) ^ (j + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [pow_succ']; ring
    have hv_eq : v ^ p ^ m - 1 = (Padic.padicLogOneAdd a + ∑' j : ℕ,
        (Padic.oneAddPowSeries a).coeff (j + 2) * ((p : ℚ_[p]) ^ m) ^ (j + 1)) *
        (p : ℚ_[p]) ^ m := by linear_combination -hsplit + htsum_mul
    rw [hv_eq, mul_div_cancel_right₀ _ hpm0, add_sub_cancel_left]
  rw [dist_eq_norm, hsub_eq]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (C := (p : ℝ) ^ (-(m : ℤ)))
    (zpow_nonneg (Nat.cast_nonneg p) _) fun j ↦ ?_).trans_lt
    ((zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega)).trans_lt hN)
  rw [norm_mul, norm_pow, norm_pow, Padic.norm_p]
  have hp_le1 : ((p : ℝ)⁻¹) ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (mod_cast hp.out.one_le))
  calc ‖(Padic.oneAddPowSeries a).coeff (j + 2)‖ * (((p : ℝ)⁻¹) ^ m) ^ (j + 1)
      ≤ 1 * (((p : ℝ)⁻¹) ^ m) ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (Padic.norm_coeff_oneAddPowSeries_le_one ha _) (by positivity)
    _ = ((p : ℝ)⁻¹) ^ m * (((p : ℝ)⁻¹) ^ m) ^ j := by rw [one_mul, pow_succ']
    _ ≤ ((p : ℝ)⁻¹) ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hp_le1)
        (by positivity)
    _ = (p : ℝ) ^ (-(m : ℤ)) := by rw [mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]

private lemma tendsto_measure_unitsPowCharacter_one {p : ℕ} [hp : Fact p.Prime]
    (μ : D(ℤ_[p]ˣ, ℤ_[p])) :
    Tendsto (fun m : ℕ ↦ (μ (unitsPowCharacter p ((p - 1) * p ^ m)).toContinuousMap : ℚ_[p]))
      atTop (𝓝 (μ 1 : ℚ_[p])) := by
  have hchar : Tendsto (fun m : ℕ ↦ (unitsPowCharacter p ((p - 1) * p ^ m)).toContinuousMap)
      atTop (𝓝 (1 : C(ℤ_[p]ˣ, ℤ_[p]))) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_pow_neg_lt p hε
    refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
    refine ((ContinuousMap.norm_le _ (zpow_nonneg (by positivity) _)).mpr fun u ↦ ?_).trans_lt
      ((zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le)
        (by omega : -(m + 1 : ℤ) ≤ -(N : ℤ))).trans_lt hN)
    have hu1 : u ^ (p - 1) ∈ unitsPrincipal p 1 := by
      rw [mem_unitsPrincipal_one_iff_toZMod, Units.val_pow_eq_pow_val, map_pow]
      exact ZMod.pow_card_sub_one_eq_one (mt (toZMod_eq_zero_iff_dvd _).mp
        (fun h ↦ not_isUnit_iff_dvd.mpr h u.isUnit))
    have hum := pow_pow_mem_unitsPrincipal one_pos hu1 m
    rw [← pow_mul, mem_unitsPrincipal_iff_norm,
      show (-((1 + m : ℕ) : ℤ)) = -(m + 1 : ℤ) by push_cast; ring] at hum
    simpa [sub_apply, unitsPowCharacter_apply, Units.val_pow_eq_pow_val] using hum
  exact ((PadicInt.isEmbedding_coe_ringHom.continuous.comp (map_continuous μ)).tendsto 1).comp hchar
end VolkenbornMazurIntegration
end PadicInt

namespace AbstractMeasure
open PadicInt
/-- **Trivial-character value of the Kubota--Leopoldt numerator measure**: for every odd prime
`p ≠ 2` and every unit `c : ℤ_[p]ˣ`,
`kubotaLeopoldtNumerator c 1 = -(1 - p⁻¹) (p - 1)⁻¹ log(c^{p - 1})` in `ℚ_[p]`. -/
theorem kubotaLeopoldtNumerator_one_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ_[p]ˣ) :
    (kubotaLeopoldtNumerator c 1 : ℚ_[p]) = -(1 - (p : ℚ_[p])⁻¹) * ((p : ℚ_[p]) - 1)⁻¹ *
      Padic.padicLogOneAdd ((((c : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) - 1) := by
  have hc₀ : ¬ (p : ℤ) ∣ (1 + p : ℤ) := fun hdvd ↦ by
    have := Int.le_of_dvd one_pos ((dvd_add_left (dvd_refl (p : ℤ))).mp hdvd)
    have := hp.out.two_le; omega
  let u₀ := oneAddPUnit p; let χ (m : ℕ) := unitsPowCharacter p ((p - 1) * p ^ m)
  have h_c₀ : (kubotaLeopoldtNumerator u₀ 1 : ℚ_[p]) = -(1 - (p : ℚ_[p])⁻¹) * ((p : ℚ_[p]) - 1)⁻¹ *
      Padic.padicLogOneAdd ((((u₀ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) - 1) := by
    rw [show u₀ = intUnit hc₀ by ext; simp [u₀, val_oneAddPUnit, val_intUnit]]
    simpa only [val_intUnit, PadicInt.coe_intCast, Int.cast_add, Int.cast_one, Int.cast_natCast,
      PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_natCast] using
      kubotaLeopoldtNumerator_intUnit_one_eq hp2 hc₀
  have hnorm_pow_le (u : ℤ_[p]ˣ) : ‖((u : ℤ_[p]) : ℚ_[p]) ^ (p - 1) - 1‖ ≤ (p : ℝ)⁻¹ :=
    norm_pow_sub_one_le_inv_of_not_dvd (fun h ↦ not_isUnit_iff_dvd.mpr h u.isUnit)
  have hcross (m : ℕ) : ((((u₀ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ (p ^ m) - 1) / (p : ℚ_[p]) ^ m *
        (kubotaLeopoldtNumerator c (χ m).toContinuousMap : ℚ_[p]) =
      ((((c : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) ^ (p ^ m) - 1) / (p : ℚ_[p]) ^ m *
        (kubotaLeopoldtNumerator u₀ (χ m).toContinuousMap : ℚ_[p]) := by
    have hsym := congrArg (fun μ : D(ℤ_[p]ˣ, ℤ_[p]) ↦ (μ (χ m).toContinuousMap : ℚ_[p]))
      (dirac_sub_one_mul_kubotaLeopoldtNumerator_comm u₀ c)
    rw [← ContinuousMonoidHom.characterIntegralAlgHom_apply,
      ← ContinuousMonoidHom.characterIntegralAlgHom_apply, map_mul, map_mul, map_sub, map_sub,
      map_one, ContinuousMonoidHom.characterIntegralAlgHom_dirac,
      ContinuousMonoidHom.characterIntegralAlgHom_dirac,
      ContinuousMonoidHom.characterIntegralAlgHom_apply,
      ContinuousMonoidHom.characterIntegralAlgHom_apply] at hsym
    push_cast [χ, unitsPowCharacter_apply] at hsym
    rw [← pow_mul, ← pow_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, hsym]
  have heq_lim := tendsto_nhds_unique (((tendsto_pow_sub_one_div_pow_padicLogOneAdd hp2
      (hnorm_pow_le u₀)).mul (tendsto_measure_unitsPowCharacter_one
      (kubotaLeopoldtNumerator c))).congr hcross)
    ((tendsto_pow_sub_one_div_pow_padicLogOneAdd hp2 (hnorm_pow_le c)).mul
      (tendsto_measure_unitsPowCharacter_one (kubotaLeopoldtNumerator u₀)))
  rw [h_c₀] at heq_lim
  have hlog_ne : Padic.padicLogOneAdd ((((u₀ : ℤ_[p]) : ℚ_[p]) ^ (p - 1)) - 1) ≠ 0 := by
    refine norm_ne_zero_iff.mp ?_
    rw [Padic.norm_padicLogOneAdd_eq (Padic.isLogExpConvergent_of_norm_le_inv hp2
        (hnorm_pow_le u₀)), norm_ne_zero_iff, sub_ne_zero, val_oneAddPUnit]
    have hnat : (1 + p) ^ (p - 1) ≠ 1 :=
      (Nat.one_lt_pow (by have := hp.out.two_le; omega) (by have := hp.out.pos; omega)).ne'
    intro heq; apply hnat; exact_mod_cast (by simpa using heq : ((1 + p : ℕ) : ℚ_[p]) ^ (p - 1) = 1)
  apply mul_left_cancel₀ hlog_ne; rw [heq_lim]; ring

/-- Logarithmic form of `AbstractMeasure.kubotaLeopoldtNumerator_one_eq` via `NormedSpace.log`. -/
theorem kubotaLeopoldtNumerator_one_eq_log {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : ℤ_[p]ˣ) :
    (kubotaLeopoldtNumerator c 1 : ℚ_[p]) =
      -(p : ℚ_[p])⁻¹ * NormedSpace.log ((((c : ℤ_[p]) : ℚ_[p]) ^ (p - 1))) := by
  have hfac : -(1 - (p : ℚ_[p])⁻¹) * ((p : ℚ_[p]) - 1)⁻¹ = -(p : ℚ_[p])⁻¹ := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hp1 : (p : ℚ_[p]) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hp.out.ne_one
    field_simp [hp0, hp1]
  rw [kubotaLeopoldtNumerator_one_eq hp2 c, Padic.padicLogOneAdd_eq_log, add_sub_cancel, hfac]

section Witnesses
private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete $3$-adic benchmark witness: $E_{1, 2}(0 + 3\mathbb{Z}_3) = 1/2$. -/
theorem bernoulliRegDist_three_witness_zero : bernoulliRegDist 3 1 2 1 0 = 1 / 2 := by
  rw [bernoulliRegDist_one]; simp only [Int.cast_ofNat]
  rw [show Ring.inverse (2 : ZMod (3 ^ 1)) * 0 = 0 by ring]; norm_num

/-- Concrete $3$-adic benchmark witness: $E_{1, 2}(1 + 3\mathbb{Z}_3) = -1/2$. -/
theorem bernoulliRegDist_three_witness_one : bernoulliRegDist 3 1 2 1 1 = -1 / 2 := by
  rw [bernoulliRegDist_one]; simp only [Int.cast_ofNat]
  let u : (ZMod (3 ^ 1))ˣ := ⟨2, 2, by decide, by decide⟩
  rw [show Ring.inverse (2 : ZMod (3 ^ 1)) * 1 = 2 by
      change Ring.inverse (u : ZMod (3 ^ 1)) * 1 = 2; rw [Ring.inverse_unit, mul_one]; rfl,
    show (1 : ZMod (3 ^ 1)).val = 1 by decide, show (2 : ZMod (3 ^ 1)).val = 2 by decide]; norm_num

/-- Non-vanishing $3$-adic witness: $\lambda_{1 + 3}(1) \ne 0$. -/
theorem kubotaLeopoldtNumerator_oneAddPUnit_three_one_ne_zero :
    kubotaLeopoldtNumerator (oneAddPUnit 3) 1 ≠ 0 := by
  intro h0; have hval := congrArg (fun z : ℤ_[3] ↦ (z : ℚ_[3])) h0
  rw [PadicInt.coe_zero, kubotaLeopoldtNumerator_one_eq (p := 3) (by decide)] at hval
  have h15 : (((oneAddPUnit 3 : ℤ_[3]) : ℚ_[3]) ^ (3 - 1)) - 1 = (15 : ℚ_[3]) := by
    rw [val_oneAddPUnit, show 3 - 1 = 2 from rfl, PadicInt.coe_add, PadicInt.coe_one,
      PadicInt.coe_natCast]; norm_num
  have hle : ‖(((oneAddPUnit 3 : ℤ_[3]) : ℚ_[3]) ^ (3 - 1)) - 1‖ ≤ (3 : ℝ)⁻¹ := by
    rw [h15, show (15 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) * ((5 : ℕ) : ℚ_[3]) by norm_num, norm_mul,
      Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 5)
  have hlog : Padic.padicLogOneAdd ((((oneAddPUnit 3 : ℤ_[3]) : ℚ_[3]) ^ (3 - 1)) - 1) ≠ 0 := by
    refine norm_ne_zero_iff.mp ?_
    rw [Padic.norm_padicLogOneAdd_eq (Padic.isLogExpConvergent_of_norm_le_inv (p := 3)
        (by decide) hle), norm_ne_zero_iff, h15]; norm_num
  exact absurd hval (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (by norm_num)) hlog)
end Witnesses
end AbstractMeasure
