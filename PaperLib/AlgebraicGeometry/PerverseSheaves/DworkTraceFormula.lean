/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkMatrixTrace
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkSplitting
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Dwork's Frobenius Trace Formula for Torus Hypersurfaces

Develops multivariate overconvergent power series over `ℂ_[p]`, Dwork's Frobenius operator matrix,
and Teichmüller orthogonality to prove Dwork's trace formula and torus zeta `p`-adic meromorphy.

## Main definitions
* `mvNorm`, `mvBox`, `mvMonomial`, `mvOne`, `mvConv`, `mvProd`, `mvFrob`, `mvSingle`, `mvEval`,
  `dworkMatrix`, `mvFrobIter`, `torusHypersurfaceCount`, `dworkExpSum`, `dworkPolySeries`,
  `dworkPolyDecay`

## Main results
* `pow_mul_torusHypersurfaceCount_eq`, `dworkExpSum_eq_trace`,
  `exists_entire_quotient_torusHypersurface`
-/

@[expose] public section

open Filter Topology
open scoped PowerSeries

namespace AlgebraicGeometry.Dwork

section MultiIndex

variable {d : ℕ}

/-- Total degree `|u| = ∑ i, u i` of a multi-index `u : Fin d → ℕ`. -/
def mvNorm (u : Fin d → ℕ) : ℕ := ∑ i : Fin d, u i

/-- Coordinatewise box `{v : Fin d → ℕ | v ≤ u}` as a `Finset`. -/
def mvBox (u : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (u i + 1)

/-- Membership in `mvBox u` is equivalent to coordinatewise `v ≤ u`. -/
@[simp, grind =]
theorem mem_mvBox {u v : Fin d → ℕ} : v ∈ mvBox u ↔ v ≤ u := by
  simp only [mvBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, Pi.le_def]

/-- The multi-index total degree of `0` is `0`. -/
@[simp, grind =]
theorem mvNorm_zero : mvNorm (0 : Fin d → ℕ) = 0 := by
  simp [mvNorm]

/-- The multi-index total degree is additive. -/
theorem mvNorm_add (u v : Fin d → ℕ) : mvNorm (u + v) = mvNorm u + mvNorm v := by
  simp [mvNorm, Finset.sum_add_distrib]

/-- Total degree satisfies `mvNorm (u - v) + mvNorm v = mvNorm u` when `v ≤ u`. -/
theorem mvNorm_sub {u v : Fin d → ℕ} (h : v ≤ u) : mvNorm (u - v) + mvNorm v = mvNorm u := by
  rw [← mvNorm_add]
  congr 1
  ext i
  exact Nat.sub_add_cancel (h i)

/-- Scalar multiplication scales the multi-index total degree by `k`. -/
theorem mvNorm_smul (k : ℕ) (u : Fin d → ℕ) : mvNorm (k • u) = k * mvNorm u := by
  simp [mvNorm, Finset.mul_sum]

/-- Multi-index total degree tends to `+∞` along the cofinite filter. -/
theorem tendsto_mvNorm_cofinite_atTop :
    Tendsto (mvNorm (d := d)) cofinite atTop := by
  rw [tendsto_atTop]
  intro B
  refine eventually_cofinite.mpr ?_
  let S : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (B + 1)
  refine S.finite_toSet.subset fun u hu ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hu
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : u i ≤ mvNorm u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Monomial evaluation `t^u = ∏ i, (t i) ^ (u i)` in any commutative monoid. -/
def mvMonomial {R : Type*} [CommMonoid R] (t : Fin d → R) (u : Fin d → ℕ) : R :=
  ∏ i : Fin d, (t i) ^ (u i)

/-- Evaluating the degree-zero monomial gives `1`. -/
@[simp, grind =]
theorem mvMonomial_zero {R : Type*} [CommMonoid R] (t : Fin d → R) :
    mvMonomial t 0 = 1 := by
  simp [mvMonomial]

/-- Monomial evaluation sends multi-index addition to multiplication. -/
theorem mvMonomial_add {R : Type*} [CommMonoid R] (t : Fin d → R) (u v : Fin d → ℕ) :
    mvMonomial t (u + v) = mvMonomial t u * mvMonomial t v := by
  simp only [mvMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Monomial evaluation sends scalar multiplication `k • u` to the `k`-th power. -/
theorem mvMonomial_smul {R : Type*} [CommMonoid R] (t : Fin d → R) (k : ℕ) (u : Fin d → ℕ) :
    mvMonomial t (k • u) = (mvMonomial t u) ^ k := by
  simp only [mvMonomial, Pi.smul_apply, smul_eq_mul, mul_comm k, pow_mul, Finset.prod_pow]

/-- Raising the evaluation point coordinates to the `k`-th power scales the exponent by `k`. -/
theorem mvMonomial_pow_base {R : Type*} [CommMonoid R] (t : Fin d → R) (k : ℕ) (u : Fin d → ℕ) :
    mvMonomial (fun i ↦ (t i) ^ k) u = mvMonomial t (k • u) := by
  simp only [mvMonomial, Pi.smul_apply, smul_eq_mul, ← pow_mul]

/-- Monomial evaluation on the closed unit polydisc in `ℂ_[p]` has norm at most `1`. -/
theorem norm_mvMonomial_le_one {p : ℕ} [Fact p.Prime] {t : Fin d → ℂ_[p]}
    (ht : ∀ i, ‖t i‖ ≤ 1) (u : Fin d → ℕ) : ‖mvMonomial t u‖ ≤ 1 := by
  rw [mvMonomial, norm_prod]
  have haux : ∀ s : Finset (Fin d), ∏ i ∈ s, ‖(t i) ^ (u i)‖ ≤ 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (ht i)) ih
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact haux Finset.univ

/-- Multiplicative identity for multi-index convolution. -/
def mvOne {R : Type*} [Zero R] [One R] : (Fin d → ℕ) → R :=
  fun u ↦ if u = 0 then 1 else 0

/-- Cauchy convolution of two multi-index coefficient tables. -/
def mvConv {R : Type*} [CommSemiring R] (f g : (Fin d → ℕ) → R) : (Fin d → ℕ) → R :=
  fun u ↦ ∑ v ∈ mvBox u, f v * g (u - v)

/-- `mvOne` is a left identity for multi-index Cauchy convolution. -/
@[simp, grind =]
theorem mvConv_one_left {R : Type*} [CommSemiring R] (f : (Fin d → ℕ) → R) :
    mvConv mvOne f = f := by
  ext u
  rw [mvConv, Finset.sum_eq_single (0 : Fin d → ℕ)]
  · have hsub : u - 0 = u := by ext i; exact Nat.sub_zero (u i)
    simp [mvOne, hsub]
  · intro v _ hv
    simp [mvOne, hv]
  · intro h0
    exact (h0 (mem_mvBox.mpr fun i ↦ Nat.zero_le (u i))).elim

/-- Multi-index Cauchy convolution is commutative. -/
theorem mvConv_comm {R : Type*} [CommSemiring R] (f g : (Fin d → ℕ) → R) :
    mvConv f g = mvConv g f := by
  ext u
  rw [mvConv, mvConv]
  refine Finset.sum_bij (fun v _ ↦ u - v) ?_ ?_ ?_ ?_
  · intro v _
    exact mem_mvBox.mpr fun i ↦ Nat.sub_le (u i) (v i)
  · intro v₁ hv₁ v₂ hv₂ heq
    have h₁ := mem_mvBox.mp hv₁
    have h₂ := mem_mvBox.mp hv₂
    ext i
    have hi : u i - v₁ i = u i - v₂ i := congrFun heq i
    have h1i : v₁ i ≤ u i := h₁ i
    have h2i : v₂ i ≤ u i := h₂ i
    omega
  · intro w hw
    have hle := mem_mvBox.mp hw
    refine ⟨u - w, mem_mvBox.mpr fun i ↦ Nat.sub_le (u i) (w i), ?_⟩
    ext i
    have hi : w i ≤ u i := hle i
    simp only [Pi.sub_apply]
    omega
  · intro v hv
    have hle := mem_mvBox.mp hv
    rw [mul_comm]
    congr 2
    ext i
    have hi : v i ≤ u i := hle i
    simp only [Pi.sub_apply]
    omega

/-- `mvOne` is a right identity for multi-index Cauchy convolution. -/
@[simp, grind =]
theorem mvConv_one_right {R : Type*} [CommSemiring R] (f : (Fin d → ℕ) → R) :
    mvConv f mvOne = f := by
  rw [mvConv_comm, mvConv_one_left]

/-- Multi-index Cauchy convolution is associative. -/
theorem mvConv_assoc {R : Type*} [CommSemiring R] (f g h : (Fin d → ℕ) → R) :
    mvConv (mvConv f g) h = mvConv f (mvConv g h) := by
  ext u
  simp only [mvConv, Finset.sum_mul, Finset.mul_sum]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    (mvBox u ×ˢ mvBox u).filter fun p ↦ p.1 + p.2 ≤ u
  have hL : (∑ x ∈ mvBox u, ∑ y ∈ mvBox x, f y * g (x - y) * h (u - x)) =
      ∑ p ∈ S, f p.1 * g p.2 * h (u - (p.1 + p.2)) := by
    rw [← Finset.sum_sigma (mvBox u) (fun x ↦ mvBox x)
      (fun q ↦ f q.2 * g (q.1 - q.2) * h (u - q.1))]
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have h1 := mem_mvBox.mp hq.1
      have h2 := mem_mvBox.mp hq.2
      rw [Finset.mem_filter, Finset.mem_product, mem_mvBox, mem_mvBox]
      refine ⟨⟨h2.trans h1, fun i ↦ (Nat.sub_le (q.1 i) (q.2 i)).trans (h1 i)⟩, fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [Nat.add_sub_of_le (h2 i)]
      exact h1 i
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_sigma] at hq₁ hq₂
      have h1 := mem_mvBox.mp hq₁.2
      have h2 := mem_mvBox.mp hq₂.2
      have hfst : q₁.2 = q₂.2 := (Prod.mk.inj heq).1
      have hsnd : q₁.1 - q₁.2 = q₂.1 - q₂.2 := (Prod.mk.inj heq).2
      have hq1 : q₁.1 = q₂.1 := by
        ext i
        have := h1 i; have := h2 i
        have := congrFun hfst i; have := congrFun hsnd i
        simp only [Pi.sub_apply] at *
        omega
      exact Sigma.ext hq1 (heq_of_eq hfst)
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, mem_mvBox, mem_mvBox]
        exact ⟨hp.2, fun i ↦ Nat.le_add_right (p.1 i) (p.2 i)⟩
      · exact Prod.ext rfl (by ext i; exact Nat.add_sub_cancel_left (p.1 i) (p.2 i))
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have h2 := mem_mvBox.mp hq.2
      congr 2
      ext i
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [Nat.add_sub_of_le (h2 i)]
  have hR : (∑ a ∈ mvBox u, ∑ b ∈ mvBox (u - a), f a * (g b * h (u - a - b))) =
      ∑ p ∈ S, f p.1 * (g p.2 * h (u - (p.1 + p.2))) := by
    rw [← Finset.sum_sigma (mvBox u) (fun a ↦ mvBox (u - a))
      (fun q ↦ f q.1 * (g q.2 * h (u - q.1 - q.2)))]
    refine Finset.sum_bij (fun q _ ↦ (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_sigma] at hq
      have h1 := mem_mvBox.mp hq.1
      have h2 := mem_mvBox.mp hq.2
      rw [Finset.mem_filter, Finset.mem_product, mem_mvBox, mem_mvBox]
      refine ⟨⟨h1, fun i ↦ (h2 i).trans (Nat.sub_le (u i) (q.1 i))⟩, fun i ↦ ?_⟩
      have := h1 i; have := h2 i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega
    · intro q₁ _ q₂ _ heq
      exact Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, mem_mvBox] at hp
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, mem_mvBox, mem_mvBox]
      refine ⟨hp.1.1, fun i ↦ ?_⟩
      have := hp.2 i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega
    · intro q _
      congr 3
      ext i
      exact (Nat.sub_add_eq (u i) (q.1 i) (q.2 i)).symm
  rw [hL, hR]
  exact Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _

/-- Finite convolution product of multi-index series. -/
def mvProd {α R : Type*} [CommSemiring R] (s : Finset α) (g : α → (Fin d → ℕ) → R) :
    (Fin d → ℕ) → R :=
  Finset.fold (hc := ⟨mvConv_comm⟩) (ha := ⟨mvConv_assoc⟩) mvConv mvOne g s

/-- The empty convolution product equals `mvOne`. -/
@[simp, grind =]
theorem mvProd_empty {α R : Type*} [CommSemiring R] (g : α → (Fin d → ℕ) → R) :
    mvProd ∅ g = mvOne :=
  Finset.fold_empty (op := mvConv) (hc := ⟨mvConv_comm⟩) (ha := ⟨mvConv_assoc⟩)

/-- Inserting a fresh index into `mvProd` convolves on the left. -/
theorem mvProd_insert {α R : Type*} [DecidableEq α] [CommSemiring R] {a : α} {s : Finset α}
    (ha : a ∉ s) (g : α → (Fin d → ℕ) → R) :
    mvProd (insert a s) g = mvConv (g a) (mvProd s g) :=
  Finset.fold_insert (op := mvConv) (hc := ⟨mvConv_comm⟩) (ha := ⟨mvConv_assoc⟩) ha

/-- Frobenius expansion `(F(X^k))_u = F(u / k)` if `k ∣ u i` for all `i`, else `0`. -/
def mvFrob {R : Type*} [Zero R] (k : ℕ) (F : (Fin d → ℕ) → R) : (Fin d → ℕ) → R :=
  fun u ↦ if ∀ i, k ∣ u i then F (fun i ↦ u i / k) else 0

/-- Single-monomial composition `θ(c * X^w)` when `w 0 = 1` in `Fin (n + 1) → ℕ`. -/
noncomputable def mvSingle {n : ℕ} {R : Type*} [CommSemiring R] (c : R) (w : Fin (n + 1) → ℕ)
    (θ : R⟦X⟧) : (Fin (n + 1) → ℕ) → R :=
  fun u ↦ if u = u 0 • w then PowerSeries.coeff (u 0) θ * c ^ (u 0) else 0

end MultiIndex

section DecayAndEval

variable {p d : ℕ} [Fact p.Prime]

/-- A geometrically decaying multi-index series is summable on the closed unit polydisc. -/
theorem summable_mvEval {F : (Fin d → ℕ) → ℂ_[p]} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hF : ∀ u, ‖F u‖ ≤ ρ ^ (mvNorm u)) {t : Fin d → ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1) :
    Summable fun u : Fin d → ℕ ↦ F u * mvMonomial t u := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).comp tendsto_mvNorm_cofinite_atTop)
  rw [norm_mul]
  calc
    ‖F u‖ * ‖mvMonomial t u‖ ≤ ρ ^ (mvNorm u) * 1 :=
      mul_le_mul (hF u) (norm_mvMonomial_le_one ht u) (norm_nonneg _) (pow_nonneg hρ₀ _)
    _ = ρ ^ (mvNorm u) := mul_one _

/-- Evaluation of a multi-index series at `t : Fin d → ℂ_[p]` as an unconditional `tsum`. -/
noncomputable def mvEval (F : (Fin d → ℕ) → ℂ_[p]) (t : Fin d → ℂ_[p]) : ℂ_[p] :=
  ∑' u : Fin d → ℕ, F u * mvMonomial t u

/-- The convolution unit `mvOne` satisfies geometric decay for every `ρ ≥ 0`. -/
theorem mvDecay_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (u : Fin d → ℕ) :
    ‖(mvOne : (Fin d → ℕ) → ℂ_[p]) u‖ ≤ ρ ^ (mvNorm u) := by
  dsimp only [mvOne]
  split_ifs with h
  · subst h; simp
  · simp [pow_nonneg hρ₀]

/-- Ultrametric geometric decay is preserved under multi-index Cauchy convolution. -/
theorem mvDecay_conv {f g : (Fin d → ℕ) → ℂ_[p]} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hf : ∀ u, ‖f u‖ ≤ ρ ^ (mvNorm u)) (hg : ∀ u, ‖g u‖ ≤ ρ ^ (mvNorm u)) (u : Fin d → ℕ) :
    ‖mvConv f g u‖ ≤ ρ ^ (mvNorm u) := by
  rw [mvConv]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ₀ _) fun v hv ↦ ?_
  have hle := mem_mvBox.mp hv
  rw [norm_mul]
  calc
    ‖f v‖ * ‖g (u - v)‖ ≤ ρ ^ (mvNorm v) * ρ ^ (mvNorm (u - v)) :=
      mul_le_mul (hf v) (hg (u - v)) (norm_nonneg _) (pow_nonneg hρ₀ _)
    _ = ρ ^ (mvNorm (u - v) + mvNorm v) := by rw [← pow_add, add_comm]
    _ = ρ ^ (mvNorm u) := by rw [mvNorm_sub hle]

/-- Ultrametric geometric decay is preserved under finite convolution products. -/
theorem mvDecay_prod {α : Type*} (s : Finset α) (g : α → (Fin d → ℕ) → ℂ_[p]) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hg : ∀ a ∈ s, ∀ u, ‖g a u‖ ≤ ρ ^ (mvNorm u)) (u : Fin d → ℕ) :
    ‖mvProd s g u‖ ≤ ρ ^ (mvNorm u) := by
  classical
  induction s using Finset.induction generalizing u with
  | empty => simpa using mvDecay_one hρ₀ u
  | insert a s ha ih =>
    rw [mvProd_insert ha]
    exact mvDecay_conv hρ₀ (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) u

/-- Frobenius substitution `X ↦ X^k` changes geometric decay rate `σ` to `σ^(1/k)`. -/
theorem mvDecay_frob {F : (Fin d → ℕ) → ℂ_[p]} {σ : ℝ} (hσ₀ : 0 < σ)
    (hF : ∀ u, ‖F u‖ ≤ σ ^ (mvNorm u)) {k : ℕ} (hk : 1 ≤ k) (u : Fin d → ℕ) :
    ‖mvFrob k F u‖ ≤ (σ ^ ((1 : ℝ) / (k : ℝ))) ^ (mvNorm u) := by
  dsimp only [mvFrob]
  have hρ₀ : 0 ≤ σ ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_nonneg hσ₀.le _
  split_ifs with hdvd
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnorm : k * mvNorm (fun i ↦ u i / k) = mvNorm u := by
      simp only [mvNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hdvd i)
    have hpow : (σ ^ ((1 : ℝ) / (k : ℝ))) ^ (mvNorm u) = σ ^ (mvNorm (fun i ↦ u i / k)) := by
      rw [← hnorm, pow_mul, ← Real.rpow_natCast (σ ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul hσ₀.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rw [hpow]
    exact hF (fun i ↦ u i / k)
  · rw [norm_zero]
    exact pow_nonneg hρ₀ _

/-- Single-monomial composition `θ(c X^w)` decays at rate `R^(-1/D)` when `|w| ≤ D`. -/
theorem mvDecay_single {n : ℕ} {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) {w : Fin (n + 1) → ℕ}
    {θ : ℂ_[p]⟦X⟧} {R : ℝ} (hR : 1 < R) (hθ : ∀ k, ‖PowerSeries.coeff k θ‖ * R ^ k ≤ 1)
    {D : ℕ} (hD1 : 1 ≤ D) (hwD : mvNorm w ≤ D) (u : Fin (n + 1) → ℕ) :
    ‖mvSingle c w θ u‖ ≤ (R ^ (-(1 : ℝ) / (D : ℝ))) ^ (mvNorm u) := by
  dsimp only [mvSingle]
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  set σ : ℝ := R ^ (-(1 : ℝ) / (D : ℝ))
  have hσ₀ : 0 < σ := Real.rpow_pos_of_pos hRpos _
  have hσ₁ : σ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hR (div_neg_of_neg_of_pos (by norm_num) hDpos)
  split_ifs with hu
  · have hσD : σ ^ D = R⁻¹ := by
      dsimp only [σ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le, neg_div, neg_mul,
        one_div_mul_cancel hDpos.ne', Real.rpow_neg_one]
    have hnorm_le : mvNorm u ≤ u 0 * D := by
      conv_lhs => rw [hu, mvNorm_smul]
      exact Nat.mul_le_mul_left (u 0) hwD
    have hcoeff_le : ‖PowerSeries.coeff (u 0) θ‖ ≤ (R⁻¹) ^ (u 0) := by
      have hpos : 0 < R ^ (u 0) := pow_pos hRpos (u 0)
      calc
        ‖PowerSeries.coeff (u 0) θ‖
            = (‖PowerSeries.coeff (u 0) θ‖ * R ^ (u 0)) * (R ^ (u 0))⁻¹ := by
              field_simp [hpos.ne']
        _ ≤ 1 * (R ^ (u 0))⁻¹ :=
            mul_le_mul_of_nonneg_right (hθ (u 0)) (inv_nonneg.mpr hpos.le)
        _ = (R⁻¹) ^ (u 0) := by rw [one_mul, inv_pow]
    rw [norm_mul, norm_pow]
    calc
      ‖PowerSeries.coeff (u 0) θ‖ * ‖c‖ ^ (u 0)
          ≤ (R⁻¹) ^ (u 0) * 1 :=
            mul_le_mul hcoeff_le (pow_le_one₀ (norm_nonneg c) hc)
              (pow_nonneg (norm_nonneg c) _) (pow_nonneg (inv_nonneg.mpr hRpos.le) _)
      _ = (σ ^ D) ^ (u 0) := by rw [mul_one, hσD]
      _ = σ ^ (u 0 * D) := by rw [← pow_mul, mul_comm]
      _ ≤ σ ^ (mvNorm u) := pow_le_pow_of_le_one hσ₀.le hσ₁.le hnorm_le
  · rw [norm_zero]
    exact pow_nonneg hσ₀.le _

/-- Evaluating `mvOne` at any point yields `1`. -/
@[simp, grind =]
theorem mvEval_one (t : Fin d → ℂ_[p]) : mvEval (mvOne : (Fin d → ℕ) → ℂ_[p]) t = 1 := by
  rw [mvEval, tsum_eq_single (0 : Fin d → ℕ)]
  · simp [mvOne]
  · intro u hu; simp [mvOne, hu]

/-- Evaluation of decaying multi-index series is multiplicative on the unit polydisc. -/
theorem mvEval_conv {f g : (Fin d → ℕ) → ℂ_[p]} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ u, ‖f u‖ ≤ ρ ^ (mvNorm u)) (hg : ∀ u, ‖g u‖ ≤ ρ ^ (mvNorm u))
    {t : Fin d → ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1) :
    mvEval (mvConv f g) t = mvEval f t * mvEval g t := by
  let B : ℕ → Finset (Fin d → ℕ) := fun N ↦ mvBox (fun _ ↦ N)
  have hB_top : Tendsto B atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun u ↦ Finset.univ.sup u), fun N hN u hu ↦ mem_mvBox.mpr fun i ↦ ?_⟩
    exact (Finset.le_sup (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun u : Fin d → ℕ ↦ Finset.univ.sup u) hu).trans hN)
  have hf_lim : Tendsto (fun N ↦ ∑ u ∈ B N, f u * mvMonomial t u) atTop (𝓝 (mvEval f t)) :=
    (summable_mvEval hρ₀ hρ₁ hf ht).hasSum.comp hB_top
  have hg_lim : Tendsto (fun N ↦ ∑ v ∈ B N, g v * mvMonomial t v) atTop (𝓝 (mvEval g t)) :=
    (summable_mvEval hρ₀ hρ₁ hg ht).hasSum.comp hB_top
  have hfg_lim : Tendsto (fun N ↦ ∑ w ∈ B N, mvConv f g w * mvMonomial t w) atTop
      (𝓝 (mvEval (mvConv f g) t)) :=
    (summable_mvEval hρ₀ hρ₁ (mvDecay_conv hρ₀ hf hg) ht).hasSum.comp hB_top
  have hdiff_lim : Tendsto (fun N ↦
      (∑ u ∈ B N, f u * mvMonomial t u) * (∑ v ∈ B N, g v * mvMonomial t v) -
        ∑ w ∈ B N, mvConv f g w * mvMonomial t w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).comp (tendsto_add_atTop_nat 1))
    have hprod_eq : (∑ u ∈ B N, f u * mvMonomial t u) * (∑ v ∈ B N, g v * mvMonomial t v) =
        ∑ q ∈ B N ×ˢ B N, f q.1 * g q.2 * mvMonomial t (q.1 + q.2) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mvMonomial_add]
      ring
    have hconv_eq : ∑ w ∈ B N, mvConv f g w * mvMonomial t w =
        ∑ q ∈ (B N ×ˢ B N).filter (fun q ↦ q.1 + q.2 ∈ B N),
          f q.1 * g q.2 * mvMonomial t (q.1 + q.2) := by
      simp_rw [mvConv, Finset.sum_mul]
      rw [← Finset.sum_sigma (B N) (fun w ↦ mvBox w)
        (fun s ↦ f s.2 * g (s.1 - s.2) * mvMonomial t s.1)]
      refine Finset.sum_bij (fun s _ ↦ (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_sigma] at hs
        have h1 := mem_mvBox.mp hs.1
        have h2 := mem_mvBox.mp hs.2
        rw [Finset.mem_filter, Finset.mem_product, mem_mvBox, mem_mvBox, mem_mvBox]
        refine ⟨⟨h2.trans h1, fun i ↦ (Nat.sub_le (s.1 i) (s.2 i)).trans (h1 i)⟩, fun i ↦ ?_⟩
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [Nat.add_sub_of_le (h2 i)]
        exact h1 i
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [Finset.mem_sigma] at hs₁ hs₂
        have h1 := mem_mvBox.mp hs₁.2
        have h2 := mem_mvBox.mp hs₂.2
        have hfst : s₁.2 = s₂.2 := (Prod.mk.inj heq).1
        have hsnd : s₁.1 - s₁.2 = s₂.1 - s₂.2 := (Prod.mk.inj heq).2
        have hs1 : s₁.1 = s₂.1 := by
          ext i
          have := h1 i; have := h2 i
          have := congrFun hfst i; have := congrFun hsnd i
          simp only [Pi.sub_apply] at *
          omega
        exact Sigma.ext hs1 (heq_of_eq hfst)
      · intro q hq
        rw [Finset.mem_filter] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          exact ⟨hq.2, mem_mvBox.mpr fun i ↦ Nat.le_add_right (q.1 i) (q.2 i)⟩
        · exact Prod.ext rfl (by ext i; exact Nat.add_sub_cancel_left (q.1 i) (q.2 i))
      · intro s hs
        rw [Finset.mem_sigma] at hs
        have h2 := mem_mvBox.mp hs.2
        congr 2
        ext i
        simp only [Pi.add_apply, Pi.sub_apply]
        exact (Nat.add_sub_of_le (h2 i)).symm
    rw [hprod_eq, hconv_eq,
      ← Finset.sum_filter_add_sum_filter_not (B N ×ˢ B N) (fun q ↦ q.1 + q.2 ∈ B N),
      add_sub_cancel_left]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ₀ _) fun q hq ↦ ?_
    have hnot : ¬ q.1 + q.2 ∈ B N := (Finset.mem_filter.mp hq).2
    rw [mem_mvBox] at hnot
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, N < (q.1 + q.2) i := by
      by_contra hall
      push Not at hall
      exact hnot hall
    have hnorm_ge : N + 1 ≤ mvNorm (q.1 + q.2) :=
      hi₀.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    rw [norm_mul, norm_mul]
    calc
      ‖f q.1‖ * ‖g q.2‖ * ‖mvMonomial t (q.1 + q.2)‖
          ≤ (ρ ^ (mvNorm q.1) * ρ ^ (mvNorm q.2)) * 1 :=
            mul_le_mul
              (mul_le_mul (hf q.1) (hg q.2) (norm_nonneg _) (pow_nonneg hρ₀ _))
              (norm_mvMonomial_le_one ht (q.1 + q.2))
              (norm_nonneg _) (mul_nonneg (pow_nonneg hρ₀ _) (pow_nonneg hρ₀ _))
      _ = ρ ^ (mvNorm (q.1 + q.2)) := by rw [mul_one, ← pow_add, mvNorm_add]
      _ ≤ ρ ^ (N + 1) := pow_le_pow_of_le_one hρ₀ hρ₁.le hnorm_ge
  have hsub_zero : mvEval f t * mvEval g t - mvEval (mvConv f g) t = 0 :=
    tendsto_nhds_unique ((hf_lim.mul hg_lim).sub hfg_lim) hdiff_lim
  exact (sub_eq_zero.mp hsub_zero).symm

/-- Evaluation distributes over finite convolution products of decaying series. -/
theorem mvEval_prod {α : Type*} (s : Finset α) (g : α → (Fin d → ℕ) → ℂ_[p]) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : ∀ a ∈ s, ∀ u, ‖g a u‖ ≤ ρ ^ (mvNorm u))
    {t : Fin d → ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1) :
    mvEval (mvProd s g) t = ∏ a ∈ s, mvEval (g a) t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [mvProd_insert ha, Finset.prod_insert ha,
      mvEval_conv hρ₀ hρ₁ (hg a (Finset.mem_insert_self a s))
        (mvDecay_prod s g hρ₀ fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) ht,
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

/-- Evaluating `mvFrob k F` at `t` equals evaluating `F` at coordinatewise `k`-th powers. -/
theorem mvEval_frob {F : (Fin d → ℕ) → ℂ_[p]} {k : ℕ} (hk : 1 ≤ k) (t : Fin d → ℂ_[p]) :
    mvEval (mvFrob k F) t = mvEval F (fun i ↦ (t i) ^ k) := by
  rw [mvEval, mvEval]
  let g : (Fin d → ℕ) → (Fin d → ℕ) := fun v ↦ k • v
  have hg_inj : Function.Injective g := fun v₁ v₂ h ↦ by
    ext i
    have hi : k * v₁ i = k * v₂ i := congrFun h i
    exact Nat.eq_of_mul_eq_mul_left hk hi
  have htsum := hg_inj.tsum_eq (f := fun u ↦ mvFrob k F u * mvMonomial t u) (by
    intro u hu
    rw [Function.mem_support] at hu
    have hdvd : ∀ i, k ∣ u i := by
      by_contra hnd
      exact hu (by simp [mvFrob, hnd])
    refine ⟨fun i ↦ u i / k, ?_⟩
    ext i
    exact Nat.mul_div_cancel' (hdvd i))
  rw [← htsum]
  refine tsum_congr fun v ↦ ?_
  have hdvd : ∀ i, k ∣ (k • v) i := fun i ↦ dvd_mul_right k (v i)
  have hdiv : (fun i ↦ (k • v) i / k) = v := by
    ext i; exact Nat.mul_div_cancel_left (v i) hk
  dsimp only [g, mvFrob]
  split_ifs
  rw [hdiv, mvMonomial_pow_base]

/-- Evaluating `mvSingle c w θ` at `t` equals `θ.evalAt (c * t^w)` when `w 0 = 1`. -/
theorem mvEval_single {n : ℕ} (c : ℂ_[p]) {w : Fin (n + 1) → ℕ} (hw0 : w 0 = 1)
    (θ : ℂ_[p]⟦X⟧) (t : Fin (n + 1) → ℂ_[p]) :
    mvEval (mvSingle c w θ) t = θ.evalAt (c * mvMonomial t w) := by
  rw [mvEval, PowerSeries.evalAt_def]
  let g : ℕ → (Fin (n + 1) → ℕ) := fun k ↦ k • w
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h0 := congrFun h 0
    simpa [g, hw0] using h0
  have htsum := hg_inj.tsum_eq (f := fun u ↦ mvSingle c w θ u * mvMonomial t u) (by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases heq : u = u 0 • w
    · exact ⟨u 0, heq.symm⟩
    · exfalso
      apply hu
      dsimp only [mvSingle]
      split_ifs with h
      · exact (heq h).elim
      · exact zero_mul _)
  rw [← htsum]
  refine tsum_congr fun k ↦ ?_
  have hk0 : (k • w) 0 = k := by simp [hw0]
  dsimp only [g, mvSingle]
  rw [hk0]
  simp only [↓reduceIte, mvMonomial_smul, mul_pow, mul_assoc, smul_eq_mul]

end DecayAndEval

section DworkMatrix

variable {p d : ℕ} [Fact p.Prime]

/-- Dwork operator matrix `A_{u, v} = F(q u - v)` if `v ≤ q u`, else `0`. -/
noncomputable def dworkMatrix (q : ℕ) (F : (Fin d → ℕ) → ℂ_[p]) :
    Matrix (Fin d → ℕ) (Fin d → ℕ) ℂ_[p] :=
  fun u v ↦ if v ≤ q • u then F (q • u - v) else 0

/-- The Dwork matrix row `u` is supported in the finite box `mvBox (q • u)`. -/
theorem dworkMatrix_eq_zero_of_not_mem_mvBox (q : ℕ) (F : (Fin d → ℕ) → ℂ_[p])
    (u v : Fin d → ℕ) (hv : v ∉ mvBox (q • u)) : dworkMatrix q F u v = 0 := by
  have hnot : ¬ v ≤ q • u := fun h ↦ hv (mem_mvBox.mpr h)
  dsimp only [dworkMatrix]
  split_ifs
  rfl

/-- Iterated Frobenius product `F_m(X) = ∏_{j < m} F(X^{q^j})` defined recursively. -/
noncomputable def mvFrobIter (q : ℕ) (F : (Fin d → ℕ) → ℂ_[p]) : ℕ → (Fin d → ℕ) → ℂ_[p]
  | 0 => mvOne
  | m + 1 => mvConv (mvFrob (q ^ m) F) (mvFrobIter q F m)

/-- The `m`-fold Frobenius product `mvFrobIter q F m` decays at rate `σ^(1 / q^m)`. -/
theorem mvDecay_mvFrobIter {q : ℕ} (hq : 1 ≤ q) {F : (Fin d → ℕ) → ℂ_[p]}
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hF : ∀ u, ‖F u‖ ≤ σ ^ (mvNorm u)) :
    ∀ (m : ℕ) (u : Fin d → ℕ),
      ‖mvFrobIter q F m u‖ ≤ (σ ^ ((1 : ℝ) / ((q ^ m : ℕ) : ℝ))) ^ (mvNorm u)
  | 0, u => by
    have hρ₀ : 0 ≤ σ ^ ((1 : ℝ) / ((q ^ 0 : ℕ) : ℝ)) := Real.rpow_nonneg hσ₀.le _
    exact mvDecay_one hρ₀ u
  | m + 1, u => by
    rw [mvFrobIter]
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hq_le : ((q ^ m : ℕ) : ℝ) ≤ ((q ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right hq (Nat.le_succ m))
    have hqm_pos : (0 : ℝ) < ((q ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hqm
    have hexp : (1 : ℝ) / ((q ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((q ^ m : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hqm_pos hq_le
    have hρ_le : σ ^ ((1 : ℝ) / ((q ^ m : ℕ) : ℝ)) ≤
        σ ^ ((1 : ℝ) / ((q ^ (m + 1) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hσ₀ hσ₁.le hexp
    have hρ₀ : 0 ≤ σ ^ ((1 : ℝ) / ((q ^ (m + 1) : ℕ) : ℝ)) := Real.rpow_nonneg hσ₀.le _
    refine mvDecay_conv hρ₀ (fun v ↦ ?_) (fun v ↦ ?_) u
    · exact (mvDecay_frob hσ₀ hF hqm v).trans
        (pow_le_pow_left₀ (Real.rpow_nonneg hσ₀.le _) hρ_le _)
    · exact (mvDecay_mvFrobIter hq hσ₀ hσ₁ hF m v).trans
        (pow_le_pow_left₀ (Real.rpow_nonneg hσ₀.le _) hρ_le _)

/-- Evaluating `mvFrobIter q F m` yields the product of evaluations at `q^j`-th powers. -/
theorem mvEval_mvFrobIter {q : ℕ} (hq : 1 ≤ q) {F : (Fin d → ℕ) → ℂ_[p]}
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hF : ∀ u, ‖F u‖ ≤ σ ^ (mvNorm u))
    {t : Fin d → ℂ_[p]} (ht : ∀ i, ‖t i‖ ≤ 1) :
    ∀ m : ℕ, mvEval (mvFrobIter q F m) t =
      ∏ j ∈ Finset.range m, mvEval F (fun i ↦ (t i) ^ (q ^ j))
  | 0 => by simp [mvFrobIter]
  | m + 1 => by
    rw [mvFrobIter, Finset.prod_range_succ, mul_comm]
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hqm_pos : (0 : ℝ) < ((q ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr hqm
    have hρ₀ : 0 ≤ σ ^ ((1 : ℝ) / ((q ^ m : ℕ) : ℝ)) := Real.rpow_nonneg hσ₀.le _
    have hρ₁ : σ ^ ((1 : ℝ) / ((q ^ m : ℕ) : ℝ)) < 1 :=
      Real.rpow_lt_one hσ₀.le hσ₁ (one_div_pos.mpr hqm_pos)
    rw [mvEval_conv hρ₀ hρ₁ (mvDecay_frob hσ₀ hF hqm)
      (mvDecay_mvFrobIter hq hσ₀ hσ₁ hF m) ht,
      mvEval_frob hqm t, mvEval_mvFrobIter hq hσ₀ hσ₁ hF ht m]

/-- Explicit entry formula for the `m`-th power of the Dwork operator matrix. -/
theorem rowFinPow_dworkMatrix {q : ℕ} (hq : 1 ≤ q) (F : (Fin d → ℕ) → ℂ_[p]) :
    ∀ (m : ℕ) (u v : Fin d → ℕ),
      rowFinPow (dworkMatrix q F) (fun u ↦ mvBox (q • u)) m u v =
        if v ≤ q ^ m • u then mvFrobIter q F m (q ^ m • u - v) else 0
  | 0, u, v => by
    simp only [rowFinPow_zero, Matrix.one_apply, pow_zero, one_smul, mvFrobIter, mvOne]
    by_cases huv : u = v
    · subst huv
      have hsub : u - u = 0 := by ext i; exact Nat.sub_self (u i)
      simp [hsub]
    · split_ifs with hle hsub
      · exfalso
        apply huv
        ext i
        have h1 : v i ≤ u i := hle i
        have h2 : u i - v i = 0 := congrFun hsub i
        omega
      · rfl
      · rfl
  | m + 1, u, v => by
    rw [rowFinPow_succ]
    have hih := rowFinPow_dworkMatrix hq F m
    simp_rw [hih]
    have hqm : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    split_ifs with hv
    · rw [mvFrobIter, mvConv]
      have hterm_lhs :
          (∑ w ∈ mvBox (q • u),
            dworkMatrix q F u w *
              if v ≤ q ^ m • w then mvFrobIter q F m (q ^ m • w - v) else 0) =
          ∑ w ∈ (mvBox (q • u)).filter (fun w ↦ v ≤ q ^ m • w),
            F (q • u - w) * mvFrobIter q F m (q ^ m • w - v) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hle := mem_mvBox.mp hw
        simp only [dworkMatrix, hle, ↓reduceIte, mul_ite, mul_zero]
      have hterm_rhs :
          (∑ a ∈ mvBox (q ^ (m + 1) • u - v),
            mvFrob (q ^ m) F a * mvFrobIter q F m (q ^ (m + 1) • u - v - a)) =
          ∑ a ∈ (mvBox (q ^ (m + 1) • u - v)).filter (fun a ↦ ∀ i, q ^ m ∣ a i),
            F (fun i ↦ a i / q ^ m) * mvFrobIter q F m (q ^ (m + 1) • u - v - a) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [mvFrob, ite_mul, zero_mul]
      rw [hterm_lhs, hterm_rhs]
      refine Finset.sum_bij (fun w _ ↦ q ^ m • (q • u - w)) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter, mem_mvBox] at hw
        rw [Finset.mem_filter, mem_mvBox]
        refine ⟨fun i ↦ ?_, fun i ↦ dvd_mul_right (q ^ m) _⟩
        have h1 : w i ≤ q * u i := hw.1 i
        have h2 : v i ≤ q ^ m * w i := hw.2 i
        have hmw : q ^ m * w i ≤ q ^ m * (q * u i) := Nat.mul_le_mul_left (q ^ m) h1
        have hpow : q ^ (m + 1) * u i = q ^ m * (q * u i) := by rw [pow_succ, mul_assoc]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [Nat.mul_sub]
        omega
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_filter, mem_mvBox] at hw₁ hw₂
        ext i
        have hi : q ^ m * (q * u i - w₁ i) = q ^ m * (q * u i - w₂ i) := congrFun heq i
        have hsub : q * u i - w₁ i = q * u i - w₂ i := Nat.eq_of_mul_eq_mul_left hqm hi
        have h1 : w₁ i ≤ q * u i := hw₁.1 i
        have h2 : w₂ i ≤ q * u i := hw₂.1 i
        omega
      · intro a ha
        rw [Finset.mem_filter, mem_mvBox] at ha
        let r : Fin d → ℕ := fun i ↦ a i / q ^ m
        have hr_mul : ∀ i, q ^ m * r i = a i := fun i ↦ Nat.mul_div_cancel' (ha.2 i)
        have hr_le : r ≤ q • u := fun i ↦ by
          have ha_le : a i ≤ q ^ (m + 1) * u i - v i := ha.1 i
          have hpow : q ^ (m + 1) * u i = q ^ m * (q * u i) := by rw [pow_succ, mul_assoc]
          have hmul : q ^ m * r i ≤ q ^ m * (q * u i) := by
            rw [hr_mul i]; exact ha_le.trans (by rw [hpow]; exact Nat.sub_le _ _)
          exact Nat.le_of_mul_le_mul_left hmul hqm
        refine ⟨q • u - r, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_mvBox]
          refine ⟨fun i ↦ Nat.sub_le (q * u i) (r i), fun i ↦ ?_⟩
          have ha_le : a i ≤ q ^ (m + 1) * u i - v i := ha.1 i
          have hvi : v i ≤ q ^ (m + 1) * u i := hv i
          have hpow : q ^ (m + 1) * u i = q ^ m * (q * u i) := by rw [pow_succ, mul_assoc]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          rw [Nat.mul_sub, hr_mul i]
          omega
        · ext i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          have hri : r i ≤ q * u i := hr_le i
          rw [Nat.sub_sub_self hri, hr_mul i]
      · intro w hw
        rw [Finset.mem_filter, mem_mvBox] at hw
        have h1 : (fun i ↦ (q ^ m • (q • u - w)) i / q ^ m) = q • u - w := by
          ext i; exact Nat.mul_div_cancel_left _ hqm
        have h2 : q ^ m • w - v = q ^ (m + 1) • u - v - q ^ m • (q • u - w) := by
          ext i
          have hw1 : w i ≤ q * u i := hw.1 i
          have hw2 : v i ≤ q ^ m * w i := hw.2 i
          have hmw : q ^ m * w i ≤ q ^ m * (q * u i) := Nat.mul_le_mul_left (q ^ m) hw1
          have hpow : q ^ (m + 1) * u i = q ^ m * (q * u i) := by rw [pow_succ, mul_assoc]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          rw [Nat.mul_sub]
          omega
        rw [h1, h2]
    · refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwle := mem_mvBox.mp hw
      have hnot : ¬ v ≤ q ^ m • w := by
        intro hvw
        apply hv
        intro i
        have h1 : w i ≤ q * u i := hwle i
        have h2 : v i ≤ q ^ m * w i := hvw i
        calc
          v i ≤ q ^ m * w i := h2
          _ ≤ q ^ m * (q * u i) := Nat.mul_le_mul_left (q ^ m) h1
          _ = q ^ (m + 1) * u i := by rw [pow_succ, mul_assoc]
      split_ifs
      exact mul_zero _

/-- Two-sided ultrametric decay bound for entries of the Dwork operator matrix. -/
theorem norm_dworkMatrix_le {q : ℕ} {F : (Fin d → ℕ) → ℂ_[p]} {σ : ℝ} (hσ₀ : 0 < σ)
    (hF : ∀ u, ‖F u‖ ≤ σ ^ (mvNorm u)) (u v : Fin d → ℕ) :
    ‖dworkMatrix q F u v‖ ≤ σ ^ (((q : ℤ) * (mvNorm u : ℤ)) - (mvNorm v : ℤ)) := by
  dsimp only [dworkMatrix]
  split_ifs with hle
  · have hsub : mvNorm (q • u - v) + mvNorm v = q * mvNorm u := by
      rw [mvNorm_sub hle, mvNorm_smul]
    have hexp : ((mvNorm (q • u - v) : ℕ) : ℤ) = (q : ℤ) * (mvNorm u : ℤ) - (mvNorm v : ℤ) := by
      omega
    rw [← hexp, zpow_natCast]
    exact hF (q • u - v)
  · rw [norm_zero]
    exact zpow_nonneg hσ₀.le _

/-- For `q ≥ 2`, the Dwork diagonal weight `(q - 1) |u|` tends to `+∞` along `cofinite`. -/
theorem tendsto_dworkWeight_cofinite_atTop {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun u : Fin d → ℕ ↦ ((q : ℤ) * (mvNorm u : ℤ)) - (mvNorm u : ℤ))
      cofinite atTop := by
  have h1 : Tendsto (fun u : Fin d → ℕ ↦ (mvNorm u : ℤ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_mvNorm_cofinite_atTop
  rw [tendsto_atTop] at h1 ⊢
  intro B
  filter_upwards [h1 (max 0 B)] with u hu
  have hq' : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hnonneg : (0 : ℤ) ≤ (mvNorm u : ℤ) := Int.natCast_nonneg _
  have hmul : (mvNorm u : ℤ) ≤ ((q : ℤ) - 1) * (mvNorm u : ℤ) := by nlinarith
  have hmax : B ≤ (mvNorm u : ℤ) := (le_max_right 0 B).trans hu
  linarith

end DworkMatrix

section TeichmullerSum

/-- Multiplicative orthogonality of Teichmüller powers over `𝔽_{p^r}ˣ`. -/
theorem sum_teichLift_pow_finFieldUnits {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (k : ℕ) :
    ∑ x ∈ finFieldUnits p r, (teichLift p x : ℂ_[p]) ^ k =
      if (p ^ r - 1) ∣ k then ((p ^ r - 1 : ℕ) : ℂ_[p]) else 0 := by
  classical
  have hpr : 2 ≤ p ^ r := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
  have hpos : 0 < p ^ r - 1 := by omega
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hterm : ∀ x ∈ finFieldUnits p r, (teichLift p x : ℂ_[p]) ^ ((p ^ r - 1) * m) = 1 := by
      intro x hx
      have h1 : (teichLift p x : ℂ_[p]) ^ (p ^ r - 1) = 1 := teichLift_pow_sub_one_eq_one hr hx
      rw [pow_mul, h1, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_finFieldUnits hr]
  · have hex : ∃ x₀ ∈ finFieldUnits p r, (teichLift p x₀ : ℂ_[p]) ^ k ≠ 1 := by
      by_contra hall
      push Not at hall
      let k' : ℕ := k % (p ^ r - 1)
      have hk'_pos : 0 < k' := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
      have hk'_lt : k' < p ^ r - 1 := Nat.mod_lt k hpos
      have hpow_res : ∀ x ∈ finFieldUnits p r, x ^ k' = 1 := fun x hx ↦ by
        have h1 : (teichLift p x : ℂ_[p]) ^ (p ^ r - 1) = 1 := teichLift_pow_sub_one_eq_one hr hx
        have hk'_eq : (teichLift p x : ℂ_[p]) ^ k' = 1 := by
          have hk_eq : (teichLift p x : ℂ_[p]) ^ k = 1 := hall x hx
          conv_lhs at hk_eq => rw [← Nat.div_add_mod k (p ^ r - 1)]
          rw [pow_add, pow_mul, h1, one_pow, one_mul] at hk_eq
          exact hk_eq
        have hk'_int : (teichLift p x) ^ k' = 1 := Subtype.ext (by simpa using hk'_eq)
        have hres := congrArg (resMap p) hk'_int
        rw [map_pow, map_one, resMap_teichLift hr (finFieldUnits_subset_roots hx)] at hres
        exact hres
      let P : Polynomial (ResField p) := Polynomial.X ^ k' - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hdeg := congrArg (fun f : Polynomial (ResField p) ↦ f.coeff k') h0
        simp [P, Polynomial.coeff_one, hk'_pos.ne'] at hdeg
      have hsub : finFieldUnits p r ⊆ P.roots.toFinset := fun x hx ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp [P, hpow_res x hx]
      have hcard_le : (finFieldUnits p r).card ≤ k' := calc
        (finFieldUnits p r).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ k' := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp
      rw [card_finFieldUnits hr] at hcard_le
      omega
    rcases hex with ⟨x₀, hx₀, hne⟩
    set S : ℂ_[p] := ∑ x ∈ finFieldUnits p r, (teichLift p x : ℂ_[p]) ^ k
    have hmul : (teichLift p x₀ : ℂ_[p]) ^ k * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hcongr : ∑ x ∈ finFieldUnits p r,
          (teichLift p x₀ : ℂ_[p]) ^ k * (teichLift p x : ℂ_[p]) ^ k =
          ∑ x ∈ finFieldUnits p r, (teichLift p (x₀ * x) : ℂ_[p]) ^ k := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [← mul_pow, ← Subring.coe_mul,
          ← teichLift_mul hr (finFieldUnits_subset_roots hx₀) (finFieldUnits_subset_roots hx)]
      rw [hcongr]
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
        have h1 : x₀ ^ (p ^ r - 1) = 1 := (mem_finFieldUnits_iff hr x₀).mp hx₀
        rw [h0, zero_pow hpos.ne'] at h1
        exact zero_ne_one h1
      refine Finset.sum_bij (fun x _ ↦ x₀ * x) ?_ ?_ ?_ ?_
      · intro x hx; exact mul_mem_finFieldUnits hr hx₀ hx
      · intro x₁ _ x₂ _ h; exact mul_left_cancel₀ hx₀_ne h
      · intro y hy
        refine ⟨x₀⁻¹ * y, mul_mem_finFieldUnits hr (inv_mem_finFieldUnits hr hx₀) hy, ?_⟩
        rw [← mul_assoc, mul_inv_cancel₀ hx₀_ne, one_mul]
      · intro _ _; rfl
    have hsub : ((teichLift p x₀ : ℂ_[p]) ^ k - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Multivariate Teichmüller monomial orthogonality over `(𝔽_{p^r}ˣ)^d`. -/
theorem sum_mvMonomial_teichLift_units {p r d : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (w : Fin d → ℕ) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin d ↦ finFieldUnits p r),
        mvMonomial (fun i ↦ (teichLift p (y i) : ℂ_[p])) w =
      if ∀ i, (p ^ r - 1) ∣ w i then ((p ^ r - 1 : ℕ) : ℂ_[p]) ^ d else 0 := by
  have hprod := Finset.sum_prod_piFinset (finFieldUnits p r)
    (fun (i : Fin d) (x : ResField p) ↦ (teichLift p x : ℂ_[p]) ^ (w i))
  change ∑ y ∈ Fintype.piFinset (fun _ : Fin d ↦ finFieldUnits p r),
      ∏ i : Fin d, (teichLift p (y i) : ℂ_[p]) ^ (w i) = _
  rw [hprod]
  simp_rw [sum_teichLift_pow_finFieldUnits hr]
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end TeichmullerSum

section TraceFormula

/-- Number of solutions of `f(x₁, …, x_n) = 0` in `(𝔽_{p^{am}}ˣ)^n`. -/
noncomputable def torusHypersurfaceCount (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → ResField p //
    (∀ i, x i ∈ finFieldUnits p (a * m)) ∧ MvPolynomial.eval x f = 0}

/-- Definitional unfolding of `torusHypersurfaceCount`. -/
theorem torusHypersurfaceCount_def (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) (m : ℕ) :
    torusHypersurfaceCount p a f m =
      Nat.card {x : Fin n → ResField p //
        (∀ i, x i ∈ finFieldUnits p (a * m)) ∧ MvPolynomial.eval x f = 0} := rfl

/-- Dwork's additive character sum `S_m = ∑_{x₀, x₁, …, x_n ∈ 𝔽_{q^m}ˣ} ψ(x₀ f(x))`. -/
noncomputable def dworkExpSum (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) (m : ℕ) : ℂ_[p] :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ finFieldUnits p (a * m)),
    dworkChar p (a * m) (y 0 * MvPolynomial.eval (fun i : Fin n ↦ y i.succ) f)

private lemma eval_mem_finFieldRoots {p a m n : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hm : 1 ≤ m)
    {f : MvPolynomial (Fin n) (ResField p)} (hf : ∀ v, f.coeff v ∈ finFieldRoots p a)
    {x : Fin n → ResField p} (hx : ∀ i, x i ∈ finFieldRoots p (a * m)) :
    MvPolynomial.eval x f ∈ finFieldRoots p (a * m) := by
  have ham : 1 ≤ a * m := Nat.mul_pos ha hm
  rw [MvPolynomial.eval_eq']
  refine sum_mem_finFieldRoots ham f.support fun v _ ↦ ?_
  refine mul_mem_finFieldRoots ham
    (finFieldRoots_subset_of_dvd ha ham (dvd_mul_right a m) (hf v)) ?_
  exact prod_mem_finFieldRoots ham Finset.univ fun i _ ↦ pow_mem_finFieldRoots ham (hx i) _

/-- Character-sum relation linking torus hypersurface zero counts to `dworkExpSum`. -/
theorem pow_mul_torusHypersurfaceCount_eq {p a m n : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hm : 1 ≤ m) {f : MvPolynomial (Fin n) (ResField p)}
    (hf : ∀ v, f.coeff v ∈ finFieldRoots p a) :
    ((p ^ a : ℂ_[p]) ^ m) * (torusHypersurfaceCount p a f m : ℂ_[p]) =
      (((p ^ a : ℂ_[p]) ^ m - 1) ^ n) + dworkExpSum p a f m := by
  classical
  have ham : 1 ≤ a * m := Nat.mul_pos ha hm
  let U : Finset (Fin n → ResField p) :=
    Fintype.piFinset (fun _ : Fin n ↦ finFieldUnits p (a * m))
  let U0 : Finset (Fin n → ResField p) := U.filter fun x ↦ MvPolynomial.eval x f = 0
  have hcard_N : torusHypersurfaceCount p a f m = U0.card := by
    let e : {x : Fin n → ResField p //
        (∀ i, x i ∈ finFieldUnits p (a * m)) ∧ MvPolynomial.eval x f = 0} ≃ U0 :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr x.property.1, x.property.2⟩⟩
        invFun := fun x ↦ ⟨x.val,
          ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp x.property).1,
            (Finset.mem_filter.mp x.property).2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [torusHypersurfaceCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard_U : U.card = (p ^ (a * m) - 1) ^ n := by
    simp [U, Fintype.card_piFinset, card_finFieldUnits ham]
  have hS_split : dworkExpSum p a f m =
      ∑ x ∈ U, ∑ x₀ ∈ finFieldUnits p (a * m),
        dworkChar p (a * m) (x₀ * MvPolynomial.eval x f) := by
    rw [dworkExpSum, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun y _ ↦ (y 0, fun i : Fin n ↦ y i.succ)) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Fintype.mem_piFinset] at hy
      exact Finset.mem_product.mpr ⟨hy 0, Fintype.mem_piFinset.mpr fun i ↦ hy i.succ⟩
    · intro y₁ _ y₂ _ heq
      ext i
      cases i using Fin.cases with
      | zero => exact (Prod.mk.inj heq).1
      | succ j => exact congrFun (Prod.mk.inj heq).2 j
    · intro q hq
      rw [Finset.mem_product, Fintype.mem_piFinset] at hq
      refine ⟨Fin.cons q.1 q.2, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · cases i using Fin.cases with
        | zero => simpa using hq.1
        | succ j => simpa using hq.2 j
      · exact Prod.ext (by simp) (by ext j; simp)
    · intro _ _; rfl
  have hS_eval : dworkExpSum p a f m =
      (U0.card : ℂ_[p]) * ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) +
        ((U.filter fun x ↦ ¬ MvPolynomial.eval x f = 0).card : ℂ_[p]) * (-1) := by
    rw [hS_split, ← Finset.sum_filter_add_sum_filter_not U (fun x ↦ MvPolynomial.eval x f = 0)]
    congr 1
    · have h1 : ∀ x ∈ U0, ∑ x₀ ∈ finFieldUnits p (a * m),
          dworkChar p (a * m) (x₀ * MvPolynomial.eval x f) =
          ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) := fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2, sum_dworkChar_mul_units_zero ham]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    · have h2 : ∀ x ∈ U.filter (fun x ↦ ¬ MvPolynomial.eval x f = 0),
          ∑ x₀ ∈ finFieldUnits p (a * m),
            dworkChar p (a * m) (x₀ * MvPolynomial.eval x f) = -1 := fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        have hmem := eval_mem_finFieldRoots ha hm hf fun i ↦
          finFieldUnits_subset_roots (Fintype.mem_piFinset.mp hx.1 i)
        exact sum_dworkChar_mul_units_ne_zero ham hmem hx.2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have hcard_add : U0.card + (U.filter fun x ↦ ¬ MvPolynomial.eval x f = 0).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have h1_le : 1 ≤ p ^ (a * m) := Nat.one_le_pow _ _ hp.out.pos
  have hqm_cast : ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) = (p ^ a : ℂ_[p]) ^ m - 1 := by
    rw [Nat.cast_sub h1_le, Nat.cast_one, pow_mul, Nat.cast_pow, Nat.cast_pow]
  have hU_cast : (U.card : ℂ_[p]) = ((p ^ a : ℂ_[p]) ^ m - 1) ^ n := by
    rw [hcard_U, Nat.cast_pow, hqm_cast]
  have hcard_add_c : (U0.card : ℂ_[p]) +
      ((U.filter fun x ↦ ¬ MvPolynomial.eval x f = 0).card : ℂ_[p]) = (U.card : ℂ_[p]) := by
    exact_mod_cast hcard_add
  rw [hcard_N, hS_eval, hqm_cast]
  have hcomp : ((U.filter fun x ↦ ¬ MvPolynomial.eval x f = 0).card : ℂ_[p]) =
      ((p ^ a : ℂ_[p]) ^ m - 1) ^ n - (U0.card : ℂ_[p]) := by
    rw [← hU_cast]; exact eq_sub_of_add_eq' hcard_add_c
  rw [hcomp]
  ring

/-- The overconvergent Dwork series `F(X₀, X₁, …, X_n) = ∏_{v ∈ supp f} θ_a(c_v X₀ X^v)`. -/
noncomputable def dworkPolySeries (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) : (Fin (n + 1) → ℕ) → ℂ_[p] :=
  mvProd f.support fun v ↦
    mvSingle (teichLift p (f.coeff v) : ℂ_[p]) (Fin.cons 1 fun i ↦ v i) (dworkThetaPow p a)

/-- Overconvergent decay radius `σ < 1` for `dworkPolySeries p a f`. -/
noncomputable def dworkPolyDecay (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) : ℝ :=
  (dworkRadius p a) ^ (-(1 : ℝ) / ((max 1 (f.support.sup fun v ↦
    mvNorm (Fin.cons 1 fun i ↦ v i)) : ℕ) : ℝ))

/-- The overconvergent decay radius `dworkPolyDecay p a f` is strictly positive. -/
theorem dworkPolyDecay_pos (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) : 0 < dworkPolyDecay p a f :=
  Real.rpow_pos_of_pos (dworkRadius_pos a) _

/-- The overconvergent decay radius `dworkPolyDecay p a f` is strictly less than `1`. -/
theorem dworkPolyDecay_lt_one (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) : dworkPolyDecay p a f < 1 := by
  dsimp only [dworkPolyDecay]
  refine Real.rpow_lt_one_of_one_lt_of_neg (one_lt_dworkRadius a) ?_
  exact div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (le_max_left 1 _))

/-- Coefficientwise overconvergent decay bound for `dworkPolySeries p a f`. -/
theorem norm_dworkPolySeries_le (p a : ℕ) [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ResField p)) (u : Fin (n + 1) → ℕ) :
    ‖dworkPolySeries p a f u‖ ≤ (dworkPolyDecay p a f) ^ (mvNorm u) := by
  refine mvDecay_prod f.support _ (dworkPolyDecay_pos p a f).le (fun v hv w ↦ ?_) u
  refine mvDecay_single (norm_teichLift_le_one _) (one_lt_dworkRadius a)
    dworkThetaPow_decay (le_max_left 1 _) ?_ w
  exact (Finset.le_sup (f := fun v : Fin n →₀ ℕ ↦ mvNorm (Fin.cons 1 fun i ↦ v i)) hv).trans
    (le_max_right 1 _)

/-- Evaluating the `m`-fold Frobenius product at Teichmüller lifts recovers the Dwork character. -/
theorem mvEval_mvFrobIter_dworkPolySeries {p a m n : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hm : 1 ≤ m) {f : MvPolynomial (Fin n) (ResField p)}
    (hf : ∀ v, f.coeff v ∈ finFieldRoots p a) {y : Fin (n + 1) → ResField p}
    (hy : ∀ i, y i ∈ finFieldUnits p (a * m)) :
    mvEval (mvFrobIter (p ^ a) (dworkPolySeries p a f) m)
        (fun i ↦ (teichLift p (y i) : ℂ_[p])) =
      dworkChar p (a * m) (y 0 * MvPolynomial.eval (fun i : Fin n ↦ y i.succ) f) := by
  have hq : 1 ≤ p ^ a := Nat.one_le_pow a p (Fact.out : p.Prime).pos
  have ham : 1 ≤ a * m := Nat.mul_pos ha hm
  have hσ₀ := dworkPolyDecay_pos p a f
  have hσ₁ := dworkPolyDecay_lt_one p a f
  have hF := norm_dworkPolySeries_le p a f
  have ht : ∀ i, ‖(teichLift p (y i) : ℂ_[p])‖ ≤ 1 := fun i ↦ norm_teichLift_le_one (y i)
  rw [mvEval_mvFrobIter hq hσ₀ hσ₁ hF ht m]
  have hstep : ∀ j ∈ Finset.range m,
      mvEval (dworkPolySeries p a f) (fun i ↦ (teichLift p (y i) : ℂ_[p]) ^ ((p ^ a) ^ j)) =
      ∏ v ∈ f.support, (dworkThetaPow p a).evalAt
        ((teichLift p (f.coeff v * mvMonomial y (Fin.cons 1 fun i ↦ v i)) : ℂ_[p]) ^
          ((p ^ a) ^ j)) := by
    intro j _
    have htj : ∀ i, ‖(teichLift p (y i) : ℂ_[p]) ^ ((p ^ a) ^ j)‖ ≤ 1 := fun i ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht i)
    rw [dworkPolySeries, mvEval_prod f.support _ hσ₀.le hσ₁ (fun v hv w ↦
      mvDecay_single (norm_teichLift_le_one _) (one_lt_dworkRadius a)
        dworkThetaPow_decay (le_max_left 1 _)
        ((Finset.le_sup (f := fun v : Fin n →₀ ℕ ↦ mvNorm (Fin.cons 1 fun i ↦ v i)) hv).trans
          (le_max_right 1 _)) w) htj]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [mvEval_single _ (by simp)]
    congr 1
    have hcoeff_pow : ∀ k : ℕ, (teichLift p (f.coeff v) : ℂ_[p]) ^ ((p ^ a) ^ k) =
        (teichLift p (f.coeff v) : ℂ_[p]) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih]
        have h1 : (teichLift p (f.coeff v)) ^ (p ^ a) = teichLift p (f.coeff v) :=
          teichLift_pow_eq ha (hf v)
        exact_mod_cast congrArg (Subtype.val : 𝓞_ℂ_[p] → ℂ_[p]) h1
    have hmon_mem : mvMonomial y (Fin.cons 1 fun i ↦ v i) ∈ finFieldRoots p (a * m) := by
      rw [mvMonomial]
      exact prod_mem_finFieldRoots ham Finset.univ fun i _ ↦
        pow_mem_finFieldRoots ham (finFieldUnits_subset_roots (hy i)) _
    have hteich_mon : (teichLift p (mvMonomial y (Fin.cons 1 fun i ↦ v i)) : ℂ_[p]) =
        mvMonomial (fun i ↦ (teichLift p (y i) : ℂ_[p])) (Fin.cons 1 fun i ↦ v i) := by
      rw [mvMonomial, mvMonomial]
      let wv : Fin (n + 1) → ℕ := Fin.cons 1 fun i ↦ v i
      have hprod_teich : ∀ s : Finset (Fin (n + 1)),
          (teichLift p (∏ i ∈ s, (y i) ^ (wv i)) : ℂ_[p]) =
            ∏ i ∈ s, (teichLift p (y i) : ℂ_[p]) ^ (wv i) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp [teichLift_one]
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          have h1 : (y i) ^ (wv i) ∈ finFieldRoots p (a * m) :=
            pow_mem_finFieldRoots ham (finFieldUnits_subset_roots (hy i)) (wv i)
          have h2 : (∏ j ∈ s, (y j) ^ (wv j)) ∈ finFieldRoots p (a * m) :=
            prod_mem_finFieldRoots ham s fun j _ ↦
              pow_mem_finFieldRoots ham (finFieldUnits_subset_roots (hy j)) (wv j)
          rw [teichLift_mul ham h1 h2, Subring.coe_mul, ih,
            teichLift_pow ham (finFieldUnits_subset_roots (hy i)), Subring.coe_pow]
      exact hprod_teich Finset.univ
    have hcv_am : f.coeff v ∈ finFieldRoots p (a * m) :=
      finFieldRoots_subset_of_dvd ha ham (dvd_mul_right a m) (hf v)
    rw [teichLift_mul ham hcv_am hmon_mem, Subring.coe_mul, hteich_mon, mul_pow,
      hcoeff_pow j, mvMonomial_pow_base, mvMonomial_smul]
  rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
  have hinner : ∀ v ∈ f.support,
      (∏ j ∈ Finset.range m, (dworkThetaPow p a).evalAt
        ((teichLift p (f.coeff v * mvMonomial y (Fin.cons 1 fun i ↦ v i)) : ℂ_[p]) ^
          ((p ^ a) ^ j))) =
      dworkChar p (a * m) (f.coeff v * mvMonomial y (Fin.cons 1 fun i ↦ v i)) := by
    intro v _
    have hmem : f.coeff v * mvMonomial y (Fin.cons 1 fun i ↦ v i) ∈ finFieldRoots p (a * m) := by
      refine mul_mem_finFieldRoots ham
        (finFieldRoots_subset_of_dvd ha ham (dvd_mul_right a m) (hf v)) ?_
      exact prod_mem_finFieldRoots ham Finset.univ fun i _ ↦
        pow_mem_finFieldRoots ham (finFieldUnits_subset_roots (hy i)) _
    exact prod_dworkThetaPow_teichLift_eq ha hm hmem
  rw [Finset.prod_congr rfl hinner, ← dworkChar_sum ham f.support _ (fun v _ ↦ by
    refine mul_mem_finFieldRoots ham
      (finFieldRoots_subset_of_dvd ha ham (dvd_mul_right a m) (hf v)) ?_
    exact prod_mem_finFieldRoots ham Finset.univ fun i _ ↦
      pow_mem_finFieldRoots ham (finFieldUnits_subset_roots (hy i)) _)]
  congr 1
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mvMonomial, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, pow_one, Fin.cons_succ]
  ring

/-- Dwork's Frobenius trace formula expressing `dworkExpSum` as a nuclear operator trace. -/
theorem dworkExpSum_eq_trace {p a m n : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) (hm : 1 ≤ m)
    {f : MvPolynomial (Fin n) (ResField p)} (hf : ∀ v, f.coeff v ∈ finFieldRoots p a) :
    dworkExpSum p a f m =
      (((p ^ a : ℂ_[p]) ^ m - 1) ^ (n + 1)) *
        ∑' u : Fin (n + 1) → ℕ,
          rowFinPow (dworkMatrix (p ^ a) (dworkPolySeries p a f))
            (fun u ↦ mvBox ((p ^ a) • u)) m u u := by
  have ham : 1 ≤ a * m := Nat.mul_pos ha hm
  have hq : 1 ≤ p ^ a := Nat.one_le_pow a p hp.out.pos
  have hσ₀ := dworkPolyDecay_pos p a f
  have hσ₁ := dworkPolyDecay_lt_one p a f
  have hF := norm_dworkPolySeries_le p a f
  let U := Fintype.piFinset (fun _ : Fin (n + 1) ↦ finFieldUnits p (a * m))
  let Fm := mvFrobIter (p ^ a) (dworkPolySeries p a f) m
  have hρ₀ : 0 ≤ (dworkPolyDecay p a f) ^ ((1 : ℝ) / (((p ^ a) ^ m : ℕ) : ℝ)) :=
    Real.rpow_nonneg hσ₀.le _
  have hρ₁ : (dworkPolyDecay p a f) ^ ((1 : ℝ) / (((p ^ a) ^ m : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one hσ₀.le hσ₁
      (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.one_le_pow m (p ^ a) hq)))
  have hFm_dec := mvDecay_mvFrobIter hq hσ₀ hσ₁ hF m
  have hS1 : dworkExpSum p a f m =
      ∑ y ∈ U, ∑' w : Fin (n + 1) → ℕ,
        Fm w * mvMonomial (fun i ↦ (teichLift p (y i) : ℂ_[p])) w := by
    rw [dworkExpSum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    exact (mvEval_mvFrobIter_dworkPolySeries ha hm hf (Fintype.mem_piFinset.mp hy)).symm
  have hsum_y : ∀ y ∈ U, Summable fun w : Fin (n + 1) → ℕ ↦
      Fm w * mvMonomial (fun i ↦ (teichLift p (y i) : ℂ_[p])) w := fun y _ ↦
    summable_mvEval hρ₀ hρ₁ hFm_dec fun i ↦ norm_teichLift_le_one (y i)
  rw [hS1, ← Summable.tsum_finsetSum hsum_y]
  have hfactor : (∑' w : Fin (n + 1) → ℕ,
        ∑ y ∈ U, Fm w * mvMonomial (fun i ↦ (teichLift p (y i) : ℂ_[p])) w) =
      ∑' w : Fin (n + 1) → ℕ,
        Fm w * (if ∀ i, (p ^ (a * m) - 1) ∣ w i then
          ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) ^ (n + 1) else 0) := by
    refine tsum_congr fun w ↦ ?_
    rw [← Finset.mul_sum, sum_mvMonomial_teichLift_units ham w]
  rw [hfactor]
  have hQ_ge : 2 ≤ p ^ (a * m) := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a * m) := Nat.pow_le_pow_right hp.out.pos ham
  have hQm1_pos : 0 < p ^ (a * m) - 1 := by omega
  let g : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) := fun u ↦ (p ^ (a * m) - 1) • u
  have hg_inj : Function.Injective g := fun u₁ u₂ h ↦ by
    ext i
    exact Nat.eq_of_mul_eq_mul_left hQm1_pos (congrFun h i)
  have htsum := hg_inj.tsum_eq (f := fun w : Fin (n + 1) → ℕ ↦
      Fm w * (if ∀ i, (p ^ (a * m) - 1) ∣ w i then
        ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) ^ (n + 1) else 0)) (by
    intro w hw
    rw [Function.mem_support] at hw
    have hdvd : ∀ i, (p ^ (a * m) - 1) ∣ w i := by
      by_contra hnd
      exact hw (by simp [hnd])
    refine ⟨fun i ↦ w i / (p ^ (a * m) - 1), ?_⟩
    ext i; exact Nat.mul_div_cancel' (hdvd i))
  rw [← htsum]
  have hqm_cast : ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) = (p ^ a : ℂ_[p]) ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), Nat.cast_one, pow_mul,
      Nat.cast_pow, Nat.cast_pow]
  have hdiag : ∀ u : Fin (n + 1) → ℕ,
      Fm (g u) * (if ∀ i, (p ^ (a * m) - 1) ∣ (g u) i then
        ((p ^ (a * m) - 1 : ℕ) : ℂ_[p]) ^ (n + 1) else 0) =
      (((p ^ a : ℂ_[p]) ^ m - 1) ^ (n + 1)) *
        rowFinPow (dworkMatrix (p ^ a) (dworkPolySeries p a f))
          (fun u ↦ mvBox ((p ^ a) • u)) m u u := fun u ↦ by
    have hdvd : ∀ i, (p ^ (a * m) - 1) ∣ (g u) i := fun i ↦ dvd_mul_right _ _
    have hle : u ≤ (p ^ a) ^ m • u := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_left (u i) (Nat.one_le_pow m (p ^ a) hq)
    have hsub : (p ^ a) ^ m • u - u = g u := by
      ext i
      simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← pow_mul]
      rw [Nat.sub_mul, one_mul]
    rw [rowFinPow_dworkMatrix hq (dworkPolySeries p a f) m u u]
    split_ifs
    rw [hqm_cast, hsub, mul_comm]
  simp_rw [hdiag, tsum_mul_left]

end TraceFormula

section Meromorphy

private lemma logOf_pow_one_sub {R : Type*} [Field R] [CharZero R] (α : R) (k : ℕ) :
    PowerSeries.logOf ((1 - PowerSeries.C α * PowerSeries.X) ^ k) =
      PowerSeries.mk fun m ↦ (m : R)⁻¹ * (-(k : R) * α ^ m) := by
  induction k with
  | zero =>
    simp only [pow_zero, PowerSeries.logOf_one, Nat.cast_zero, neg_zero, zero_mul, mul_zero]
    ext m; simp
  | succ k ih =>
    have h1 : PowerSeries.constantCoeff (1 - PowerSeries.C α * PowerSeries.X) = 1 := by simp
    have hk : PowerSeries.constantCoeff ((1 - PowerSeries.C α * PowerSeries.X) ^ k) = 1 := by
      rw [map_pow, h1, one_pow]
    rw [pow_succ, PowerSeries.logOf_mul hk h1, ih, PowerSeries.logOf_one_sub_C_mul_X]
    ext m
    simp only [map_add, PowerSeries.coeff_mk, Algebra.smul_def, map_inv₀, map_natCast, ← mul_add]
    congr 1
    push_cast
    ring

private lemma logOf_pow_seqZeta {R : Type*} [Field R] [CharZero R] (c : ℕ → R) (k : ℕ) :
    PowerSeries.logOf ((PowerSeries.seqZeta c) ^ k) =
      PowerSeries.mk fun m ↦ (m : R)⁻¹ * ((k : R) * c m) := by
  induction k with
  | zero =>
    simp only [pow_zero, PowerSeries.logOf_one, Nat.cast_zero, zero_mul, mul_zero]
    ext m; simp
  | succ k ih =>
    have h1 : PowerSeries.constantCoeff (PowerSeries.seqZeta c) = 1 :=
      PowerSeries.constantCoeff_seqZeta c
    have hk : PowerSeries.constantCoeff ((PowerSeries.seqZeta c) ^ k) = 1 := by
      rw [map_pow, h1, one_pow]
    rw [pow_succ, PowerSeries.logOf_mul hk h1, ih, PowerSeries.logOf_seqZeta]
    ext m
    simp only [map_add, PowerSeries.coeff_mk, Algebra.smul_def, map_inv₀, map_natCast, ← mul_add]
    congr 1
    push_cast
    ring

private lemma constantCoeff_prod_eq_one {α R : Type*} [CommRing R] (s : Finset α)
    (g : α → R⟦X⟧) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 1) :
    PowerSeries.constantCoeff (∏ i ∈ s, g i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one hg

private lemma logOf_prod {α R : Type*} [CommRing R] [Algebra ℚ R] (s : Finset α)
    (g : α → R⟦X⟧) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 1) :
    PowerSeries.logOf (∏ i ∈ s, g i) = ∑ i ∈ s, PowerSeries.logOf (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      PowerSeries.logOf_mul (hg a (Finset.mem_insert_self a s))
        (constantCoeff_prod_eq_one s g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma isEntire_prod {α R : Type*} [NormedCommRing R] (s : Finset α) (g : α → R⟦X⟧)
    (hg : ∀ i ∈ s, (g i).IsEntire) : (∏ i ∈ s, g i).IsEntire := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma constantCoeff_rescale {R : Type*} [CommSemiring R] (a : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma map_seqZeta_ratCast {p : ℕ} [Fact p.Prime] (c : ℕ → ℕ) :
    (PowerSeries.seqZeta fun m ↦ (c m : ℚ)).map (Rat.castHom ℂ_[p]) =
      PowerSeries.seqZeta fun m ↦ (c m : ℂ_[p]) := by
  rw [PowerSeries.seqZeta_def, PowerSeries.seqZeta_def,
    map_subst_exp (Rat.castHom ℂ_[p]) _ (by simp)]
  congr 1
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp [Algebra.smul_def, map_mul, map_inv₀, map_natCast]

/-- `p`-adic meromorphy of the torus hypersurface zeta function as a quotient of entire series. -/
theorem exists_entire_quotient_torusHypersurface {p a n : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a)
    (f : MvPolynomial (Fin n) (ResField p)) (hf : ∀ v, f.coeff v ∈ finFieldRoots p a) :
    ∃ G H : ℂ_[p]⟦X⟧,
      PowerSeries.constantCoeff G = 1 ∧
      G.IsEntire ∧
      H.IsEntire ∧
      G * (PowerSeries.seqZeta fun m ↦ (torusHypersurfaceCount p a f m : ℚ)).map
          (Rat.castHom ℂ_[p]) = H := by
  let q : ℕ := p ^ a
  have hq2 : 2 ≤ q := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.out.pos ha
  let F := dworkPolySeries p a f
  let A := dworkMatrix q F
  let supp : (Fin (n + 1) → ℕ) → Finset (Fin (n + 1) → ℕ) := fun u ↦ mvBox (q • u)
  have hsupp : ∀ u w, w ∉ supp u → A u w = 0 := dworkMatrix_eq_zero_of_not_mem_mvBox q F
  have hσ₀ := dworkPolyDecay_pos p a f
  have hσ₁ := dworkPolyDecay_lt_one p a f
  have hA := norm_dworkMatrix_le (q := q) hσ₀ (norm_dworkPolySeries_le p a f)
  have hw := tendsto_dworkWeight_cofinite_atTop (d := n + 1) hq2
  obtain ⟨hD_ent, hD_const, hD_zeta⟩ :=
    charPowerSeries_isEntire_and_eq_seqZeta hsupp hσ₀ hσ₁ hA hw
  let D : ℂ_[p]⟦X⟧ := A.charPowerSeries
  let T : ℕ → ℂ_[p] := fun m ↦ ∑' u : Fin (n + 1) → ℕ, rowFinPow A supp m u u
  let qC : ℂ_[p] := (p ^ a : ℂ_[p])
  let fLin (k j : ℕ) : ℂ_[p]⟦X⟧ := (1 - PowerSeries.C (qC ^ j) * PowerSeries.X) ^ (k.choose j)
  let fDet (k j : ℕ) : ℂ_[p]⟦X⟧ := (PowerSeries.rescale (qC ^ j) D) ^ (k.choose j)
  let G₁ : ℂ_[p]⟦X⟧ :=
    (∏ j ∈ (Finset.range (n + 1)).filter (fun j ↦ Even (n - j)), fLin n j) *
    (∏ j ∈ (Finset.range (n + 2)).filter (fun j ↦ Even (n + 1 - j)), fDet (n + 1) j)
  let H₁ : ℂ_[p]⟦X⟧ :=
    (∏ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even (n - j)), fLin n j) *
    (∏ j ∈ (Finset.range (n + 2)).filter (fun j ↦ ¬ Even (n + 1 - j)), fDet (n + 1) j)
  have hLin_const : ∀ k j, PowerSeries.constantCoeff (fLin k j) = 1 := fun k j ↦ by
    simp [fLin]
  have hDet_const : ∀ k j, PowerSeries.constantCoeff (fDet k j) = 1 := fun k j ↦ by
    dsimp only [fDet, D]
    rw [map_pow, constantCoeff_rescale, hD_const, one_pow]
  have hLin_ent : ∀ k j, (fLin k j).IsEntire := fun k j ↦
    (PowerSeries.isEntire_one.sub
      ((PowerSeries.isEntire_C (qC ^ j)).mul PowerSeries.isEntire_X)).pow _
  have hDet_ent : ∀ k j, (fDet k j).IsEntire := fun k j ↦
    (hD_ent.rescale (qC ^ j)).pow _
  have hG₁_const : PowerSeries.constantCoeff G₁ = 1 := by
    rw [map_mul, constantCoeff_prod_eq_one _ _ (fun j _ ↦ hLin_const n j),
      constantCoeff_prod_eq_one _ _ (fun j _ ↦ hDet_const (n + 1) j), mul_one]
  have hH₁_const : PowerSeries.constantCoeff H₁ = 1 := by
    rw [map_mul, constantCoeff_prod_eq_one _ _ (fun j _ ↦ hLin_const n j),
      constantCoeff_prod_eq_one _ _ (fun j _ ↦ hDet_const (n + 1) j), mul_one]
  have hG₁_ent : G₁.IsEntire :=
    (isEntire_prod _ _ fun j _ ↦ hLin_ent n j).mul (isEntire_prod _ _ fun j _ ↦ hDet_ent (n + 1) j)
  have hH₁_ent : H₁.IsEntire :=
    (isEntire_prod _ _ fun j _ ↦ hLin_ent n j).mul (isEntire_prod _ _ fun j _ ↦ hDet_ent (n + 1) j)
  let Z : ℂ_[p]⟦X⟧ := PowerSeries.seqZeta fun m ↦ (torusHypersurfaceCount p a f m : ℂ_[p])
  have hZ_resc : PowerSeries.rescale qC Z =
      PowerSeries.seqZeta fun m ↦ qC ^ m * (torusHypersurfaceCount p a f m : ℂ_[p]) :=
    PowerSeries.rescale_seqZeta qC _
  have hscaled_eq : G₁ * PowerSeries.rescale qC Z = H₁ := by
    have hconstL : PowerSeries.constantCoeff (G₁ * PowerSeries.rescale qC Z) = 1 := by
      rw [map_mul, hG₁_const, hZ_resc, PowerSeries.constantCoeff_seqZeta, mul_one]
    have hlogZ : PowerSeries.logOf (PowerSeries.rescale qC Z) =
        PowerSeries.mk fun m ↦
          (m : ℂ_[p])⁻¹ * (qC ^ m * (torusHypersurfaceCount p a f m : ℂ_[p])) := by
      rw [hZ_resc, PowerSeries.logOf_seqZeta]
      ext m
      simp only [PowerSeries.coeff_mk, Algebra.smul_def, map_inv₀, map_natCast]
    rw [← PowerSeries.logOf_inj hconstL hH₁_const,
      PowerSeries.logOf_mul hG₁_const (by rw [hZ_resc, PowerSeries.constantCoeff_seqZeta]),
      hlogZ]
    have hlogLin : ∀ k j, PowerSeries.logOf (fLin k j) =
        PowerSeries.mk fun m ↦ (m : ℂ_[p])⁻¹ * (-(k.choose j : ℂ_[p]) * (qC ^ j) ^ m) :=
      fun k j ↦ logOf_pow_one_sub (qC ^ j) (k.choose j)
    have hlogDet : ∀ k j, PowerSeries.logOf (fDet k j) =
        PowerSeries.mk fun m ↦
          (m : ℂ_[p])⁻¹ * (-(k.choose j : ℂ_[p]) * ((qC ^ j) ^ m * T m)) := by
      intro k j
      have hrescD : PowerSeries.rescale (qC ^ j) D =
          PowerSeries.seqZeta fun m ↦ (qC ^ j) ^ m * (-T m) := by
        dsimp only [D, T]
        rw [hD_zeta, PowerSeries.rescale_seqZeta]
      dsimp only [fDet]
      rw [hrescD, logOf_pow_seqZeta]
      ext m
      simp only [PowerSeries.coeff_mk]
      ring
    have hlogG₁ : PowerSeries.logOf G₁ =
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ Even (n - j)),
          PowerSeries.logOf (fLin n j)) +
        (∑ j ∈ (Finset.range (n + 2)).filter (fun j ↦ Even (n + 1 - j)),
          PowerSeries.logOf (fDet (n + 1) j)) := by
      rw [PowerSeries.logOf_mul
        (constantCoeff_prod_eq_one _ _ fun j _ ↦ hLin_const n j)
        (constantCoeff_prod_eq_one _ _ fun j _ ↦ hDet_const (n + 1) j),
        logOf_prod _ _ fun j _ ↦ hLin_const n j,
        logOf_prod _ _ fun j _ ↦ hDet_const (n + 1) j]
    have hlogH₁ : PowerSeries.logOf H₁ =
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even (n - j)),
          PowerSeries.logOf (fLin n j)) +
        (∑ j ∈ (Finset.range (n + 2)).filter (fun j ↦ ¬ Even (n + 1 - j)),
          PowerSeries.logOf (fDet (n + 1) j)) := by
      rw [PowerSeries.logOf_mul
        (constantCoeff_prod_eq_one _ _ fun j _ ↦ hLin_const n j)
        (constantCoeff_prod_eq_one _ _ fun j _ ↦ hDet_const (n + 1) j),
        logOf_prod _ _ fun j _ ↦ hLin_const n j,
        logOf_prod _ _ fun j _ ↦ hDet_const (n + 1) j]
    rw [hlogG₁, hlogH₁]
    ext m
    rcases m with _ | m
    · simp [hlogLin, hlogDet]
    · simp only [map_add, map_sum, hlogLin, hlogDet, PowerSeries.coeff_mk]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← mul_add, ← mul_add, ← mul_add]
      congr 1
      have hbin : ∀ (k : ℕ) (c : ℂ_[p]),
          (qC ^ (m + 1) - 1) ^ k * c =
            (∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ Even (k - j)),
              (k.choose j : ℂ_[p]) * ((qC ^ j) ^ (m + 1) * c)) -
            (∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ¬ Even (k - j)),
              (k.choose j : ℂ_[p]) * ((qC ^ j) ^ (m + 1) * c)) := by
        intro k c
        rw [sub_eq_add_neg, add_pow, Finset.sum_mul,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun j ↦ Even (k - j)),
          sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hev : Even (k - j) := (Finset.mem_filter.mp hj).2
          rw [hev.neg_one_pow, mul_one, ← pow_mul, mul_comm (m + 1) j, pow_mul]
          ring
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hodd : Odd (k - j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
          rw [hodd.neg_one_pow, ← pow_mul, mul_comm (m + 1) j, pow_mul]
          ring
      have hN := pow_mul_torusHypersurfaceCount_eq ha (Nat.succ_pos m) hf
      have hT := dworkExpSum_eq_trace ha (Nat.succ_pos m) hf
      have hmain : qC ^ (m + 1) * (torusHypersurfaceCount p a f (m + 1) : ℂ_[p]) =
          (qC ^ (m + 1) - 1) ^ n * 1 + (qC ^ (m + 1) - 1) ^ (n + 1) * T (m + 1) := by
        rw [mul_one, hN, hT]
      rw [hmain, hbin n 1, hbin (n + 1) (T (m + 1))]
      simp only [mul_one, neg_mul, Finset.sum_neg_distrib]
      ring
  have hqC_ne : qC ≠ 0 := by
    dsimp only [qC]
    exact pow_ne_zero a (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨PowerSeries.rescale qC⁻¹ G₁, PowerSeries.rescale qC⁻¹ H₁, ?_,
    hG₁_ent.rescale qC⁻¹, hH₁_ent.rescale qC⁻¹, ?_⟩
  · rw [constantCoeff_rescale, hG₁_const]
  · rw [map_seqZeta_ratCast]
    have hresc := congrArg (PowerSeries.rescale qC⁻¹) hscaled_eq
    rw [map_mul] at hresc
    have hZ_inv : PowerSeries.rescale qC⁻¹ (PowerSeries.rescale qC Z) = Z := by
      ext m
      simp only [PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hqC_ne,
        one_pow, one_mul]
    rw [hZ_inv] at hresc
    exact hresc

end Meromorphy

end AlgebraicGeometry.Dwork
