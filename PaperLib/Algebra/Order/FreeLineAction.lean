module

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.OneManifoldRigidity
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Free Homeomorphism Actions on the Real Line and Hölder's Semi-Conjugacy Theorem

This module develops the topological and order-theoretic foundations of free actions by
homeomorphisms on $\mathbb{R}$, together with Cauchy's additive linearity criterion and the
topological decomposition of open subsets of $\mathbb{R}$ into connected components:

1. **Cauchy's functional equation**: an additive map $\varphi : \mathbb{R} \to_+ \mathbb{R}$
   continuous at a single point is globally continuous and $\mathbb{R}$-linear
   (`AddMonoidHom.map_real_smul_of_continuousAt`, `AddMonoidHom.exists_mul_of_continuousAt`).
2. **Fixed-point-free homeomorphisms of $\mathbb{R}$**: every fixed-point-free $f \in
   \mathrm{Homeo}(\mathbb{R})$ is strictly increasing, either satisfies $x < f(x)$ everywhere or
   $f(x) < x$ everywhere, has unbounded orbits in both directions, and is conjugate in
   $\mathrm{Homeo}(\mathbb{R})$ (by an orientation-preserving homeomorphism when $x < f(x)$) to
   unit translation $x \mapsto x + 1$ (`Homeomorph.exists_conj_addRight_one_of_forall_lt`,
   `Homeomorph.exists_conj_addRight_one_of_forall_ne`).
3. **Hölder's dynamical semi-conjugacy theorem**: a group $G$ acting freely on $\mathbb{R}$ by
   homeomorphisms (`Homeomorph.IsFreeAction`) carries a canonical bi-invariant Archimedean linear
   order (`g₁ ≤ g₂ ↔ ρ g₁ 0 ≤ ρ g₂ 0`), is abelian, and admits an injective homomorphism
   $\varphi : G \to (\mathbb{R}, +)$ together with a continuous, monotone, surjective
   semi-conjugacy $\psi : \mathbb{R} \to \mathbb{R}$ satisfying $\psi(\rho(g)(x)) = \psi(x) +
   \varphi(g)$ (`Homeomorph.exists_semiconj_addRight_of_isFreeAction`,
   `Homeomorph.exists_addHom_semiconj_of_isFreeAction`).
4. **Open components of $\mathbb{R}$**: every pairwise disjoint family of nonempty open subsets
   of $\mathbb{R}$ is countable (`Real.countable_of_pairwiseDisjoint_nonempty_isOpen`), and every
   connected component of an open subset of $\mathbb{R}$ is orientation-preservingly homeomorphic
   to $\mathbb{R}$ (`Real.exists_homeomorph_connectedComponentIn_of_isOpen`).

## Main declarations

- `AddMonoidHom.continuous_of_continuousAt`, `AddMonoidHom.map_real_smul_of_continuousAt`,
  `AddMonoidHom.exists_mul_of_continuousAt`: Cauchy's linearity theorem.
- `Homeomorph.strictMono_of_forall_ne`, `Homeomorph.forall_lt_or_forall_gt_of_forall_ne`,
  `Homeomorph.tendsto_pow_atTop_of_forall_lt`, `Homeomorph.tendsto_inv_pow_atBot_of_forall_lt`,
  `Homeomorph.exists_conj_addRight_one_of_forall_lt`,
  `Homeomorph.exists_conj_addRight_one_of_forall_ne`: fixed-point-free homeomorphism conjugacy.
- `Homeomorph.IsFreeAction`, `Homeomorph.exists_semiconj_addRight_of_isFreeAction`,
  `Homeomorph.exists_addHom_semiconj_of_isFreeAction`: Hölder's dynamical theorem.
- `Real.countable_of_pairwiseDisjoint_nonempty_isOpen`,
  `Real.exists_homeomorph_connectedComponentIn_of_isOpen`: 1D open-component structure.
- `Homeomorph.addRightHom`, `Homeomorph.isFreeAction_addRightHom`,
  `Homeomorph.not_isFreeAction_unitsIntSmoothHomReal`: concrete free and non-free witnesses.

## References

* Shengkui Ye, Yanxin Zhao, *The group of quasi-isometries of the real line cannot act
  effectively on the line*, arXiv:2202.04911 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### Cauchy's Additive Linearity Criterion -/

namespace AddMonoidHom

/-- An additive map $\varphi : \mathbb{R} \to_+ \mathbb{R}$ continuous at one point $x_0$ is
continuous everywhere on $\mathbb{R}$. -/
theorem continuous_of_continuousAt (φ : ℝ →+ ℝ) {x₀ : ℝ} (hcont : ContinuousAt φ x₀) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hshift : ContinuousAt (fun y : ℝ ↦ y + (x₀ - x)) x :=
    continuousAt_id.add continuousAt_const
  have hcont' : ContinuousAt φ ((fun y : ℝ ↦ y + (x₀ - x)) x) := by
    simpa [add_sub_cancel] using hcont
  have hcomp : ContinuousAt (fun y : ℝ ↦ φ (y + (x₀ - x))) x :=
    ContinuousAt.comp (g := φ) (f := fun y : ℝ ↦ y + (x₀ - x)) hcont' hshift
  have h2 : ContinuousAt (fun y : ℝ ↦ φ (y + (x₀ - x)) + φ (x - x₀)) x :=
    hcomp.add continuousAt_const
  refine h2.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← map_add]
  congr 1
  ring

/-- An additive map $\varphi : \mathbb{R} \to_+ \mathbb{R}$ continuous at one point satisfies
$\varphi(cx) = c\,\varphi(x)$ for all $c, x \in \mathbb{R}$. -/
theorem map_real_smul_of_continuousAt (φ : ℝ →+ ℝ) {x₀ : ℝ} (hcont : ContinuousAt φ x₀)
    (c x : ℝ) : φ (c * x) = c * φ x := by
  have hφ : Continuous φ := φ.continuous_of_continuousAt hcont
  have hrat : ∀ q : ℚ, φ ((q : ℝ) * x) = (q : ℝ) * φ x := fun q ↦ by
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul : (q.den : ℝ) * φ ((q : ℝ) * x) = (q.num : ℝ) * φ x := by
      have h1 : q.den • φ ((q : ℝ) * x) = φ (q.den • ((q : ℝ) * x)) :=
        (map_nsmul φ q.den ((q : ℝ) * x)).symm
      rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc] at h1
      have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def, mul_div_cancel₀ _ hden]
      rw [h1, hq]
      have h2 := map_zsmul φ q.num x
      simpa [zsmul_eq_mul] using h2
    calc
      φ ((q : ℝ) * x) = (q.den : ℝ) * φ ((q : ℝ) * x) / (q.den : ℝ) := by
        rw [mul_div_cancel_left₀ _ hden]
      _ = (q.num : ℝ) * φ x / (q.den : ℝ) := by rw [hmul]
      _ = (q : ℝ) * φ x := by rw [Rat.cast_def, div_mul_eq_mul_div]
  have hcontL : Continuous (fun t : ℝ ↦ φ (t * x)) := hφ.comp (continuous_id.mul continuous_const)
  have hcontR : Continuous (fun t : ℝ ↦ t * φ x) := continuous_id.mul continuous_const
  have heq : (fun t : ℝ ↦ φ (t * x)) = (fun t : ℝ ↦ t * φ x) :=
    DenseRange.equalizer Rat.denseRange_cast hcontL hcontR (funext hrat)
  exact congrFun heq c

/-- An additive map $\varphi : \mathbb{R} \to_+ \mathbb{R}$ continuous at one point has the form
$\varphi(x) = a x$ with $a = \varphi(1)$. -/
theorem exists_mul_of_continuousAt (φ : ℝ →+ ℝ) {x₀ : ℝ} (hcont : ContinuousAt φ x₀) :
    ∃ a : ℝ, ∀ x : ℝ, φ x = a * x :=
  ⟨φ 1, fun x ↦ by
    have h := φ.map_real_smul_of_continuousAt hcont x 1
    simpa [mul_comm] using h⟩

end AddMonoidHom

/-! ### Fixed-Point-Free Homeomorphisms of `ℝ` -/

namespace Homeomorph

private lemma exists_fixedPt_of_strictAnti (f : ℝ ≃ₜ ℝ) (hf : StrictAnti f) :
    ∃ x : ℝ, f x = x := by
  let g : ℝ → ℝ := fun x ↦ f x - x
  have hg : Continuous g := f.continuous.sub continuous_id
  rcases lt_trichotomy (f 0) 0 with hlt | heq | hgt
  · have hg0 : g 0 < 0 := sub_lt_zero.mpr hlt
    have hgf0 : 0 < g (f 0) := sub_pos.mpr (hf hlt)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hlt.le hg.continuousOn ⟨hg0.le, hgf0.le⟩
    exact ⟨x, sub_eq_zero.mp hx⟩
  · exact ⟨0, heq⟩
  · have hg0 : 0 < g 0 := sub_pos.mpr hgt
    have hgf0 : g (f 0) < 0 := sub_lt_zero.mpr (hf hgt)
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hgt.le hg.continuousOn ⟨hgf0.le, hg0.le⟩
    exact ⟨x, sub_eq_zero.mp hx⟩

/-- Every fixed-point-free self-homeomorphism of $\mathbb{R}$ is strictly increasing. -/
theorem strictMono_of_forall_ne (f : ℝ ≃ₜ ℝ) (hfree : ∀ x : ℝ, f x ≠ x) : StrictMono f := by
  rcases PaperLib.Homeomorph.strictMono_or_strictAnti f with hmono | hanti
  · exact hmono
  · obtain ⟨x, hx⟩ := exists_fixedPt_of_strictAnti f hanti
    exact absurd hx (hfree x)

/-- Every fixed-point-free self-homeomorphism $f$ of $\mathbb{R}$ satisfies either
$\forall x,\, x < f(x)$ or $\forall x,\, f(x) < x$. -/
theorem forall_lt_or_forall_gt_of_forall_ne (f : ℝ ≃ₜ ℝ) (hfree : ∀ x : ℝ, f x ≠ x) :
    (∀ x : ℝ, x < f x) ∨ (∀ x : ℝ, f x < x) := by
  have hg : Continuous (fun x : ℝ ↦ f x - x) := f.continuous.sub continuous_id
  have hne : ∀ x : ℝ, f x - x ≠ 0 := fun x ↦ sub_ne_zero.mpr (hfree x)
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · refine Or.inr fun x ↦ ?_
    by_contra h
    have hx : 0 < f x - x := lt_of_le_of_ne (sub_nonneg.mpr (not_lt.mp h)) (hne x).symm
    rcases le_total x 0 with hx0 | h0x
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 hg.continuousOn ⟨h0.le, hx.le⟩
      exact hne c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x hg.continuousOn ⟨h0.le, hx.le⟩
      exact hne c hc
  · refine Or.inl fun x ↦ ?_
    by_contra h
    have hx : f x - x < 0 := lt_of_le_of_ne (sub_nonpos.mpr (not_lt.mp h)) (hne x)
    rcases le_total x 0 with hx0 | h0x
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 hg.continuousOn ⟨hx.le, h0.le⟩
      exact hne c hc
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x hg.continuousOn ⟨hx.le, h0.le⟩
      exact hne c hc

/-- If $f \in \mathrm{Homeo}(\mathbb{R})$ satisfies $x < f(x)$ for all $x$, then
$(f^n)(x) \to +\infty$ as $n \to \infty$ for every $x \in \mathbb{R}$. -/
theorem tendsto_pow_atTop_of_forall_lt (f : ℝ ≃ₜ ℝ) (hf : ∀ x : ℝ, x < f x) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (f ^ n) x) atTop atTop := by
  have hmono : Monotone (fun n : ℕ ↦ (f ^ n) x) := monotone_nat_of_le_succ fun n ↦ by
    rw [pow_succ', mul_apply]
    exact (hf ((f ^ n) x)).le
  by_contra hnot
  have hbdd : BddAbove (range fun n : ℕ ↦ (f ^ n) x) := by
    rw [tendsto_atTop_atTop] at hnot
    push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨m, hm, hmlt⟩ := hB n
    exact (hmono hm).trans hmlt.le
  have htend : Tendsto (fun n : ℕ ↦ (f ^ n) x) atTop (𝓝 (⨆ n : ℕ, (f ^ n) x)) :=
    tendsto_atTop_ciSup hmono hbdd
  set s : ℝ := ⨆ n : ℕ, (f ^ n) x
  have hshift : Tendsto (fun n : ℕ ↦ (f ^ (n + 1)) x) atTop (𝓝 s) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hf_tend : Tendsto (fun n : ℕ ↦ f ((f ^ n) x)) atTop (𝓝 (f s)) :=
    (f.continuous.tendsto s).comp htend
  have hshift' : (fun n : ℕ ↦ (f ^ (n + 1)) x) = (fun n : ℕ ↦ f ((f ^ n) x)) :=
    funext fun n ↦ by rw [pow_succ', mul_apply]
  rw [hshift'] at hshift
  have hfix : f s = s := tendsto_nhds_unique hf_tend hshift
  exact (hf s).ne' hfix

/-- If $f \in \mathrm{Homeo}(\mathbb{R})$ satisfies $x < f(x)$ for all $x$, then
$(f^{-n})(x) \to -\infty$ as $n \to \infty$ for every $x \in \mathbb{R}$. -/
theorem tendsto_inv_pow_atBot_of_forall_lt (f : ℝ ≃ₜ ℝ) (hf : ∀ x : ℝ, x < f x) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (f⁻¹ ^ n) x) atTop atBot := by
  have hfinv : ∀ y : ℝ, f⁻¹ y < y := fun y ↦ by
    have := hf (f⁻¹ y)
    have hcancel : f (f⁻¹ y) = y := f.apply_symm_apply y
    linarith
  let g : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (f⁻¹.trans (Homeomorph.neg ℝ))
  have hg : ∀ y : ℝ, y < g y := fun y ↦ by
    change y < -(f⁻¹ (-y))
    linarith [hfinv (-y)]
  have hpow : ∀ n : ℕ, (g ^ n) (-x) = -((f⁻¹ ^ n) x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      change -(f⁻¹ (- -((f⁻¹ ^ n) x))) = -(f⁻¹ ((f⁻¹ ^ n) x))
      simp
  have ht := tendsto_pow_atTop_of_forall_lt g hg (-x)
  have hneg : Tendsto (fun n : ℕ ↦ -((g ^ n) (-x))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ht
  refine hneg.congr fun n ↦ ?_
  rw [hpow n, neg_neg]

private lemma zpow_add_one_apply (f : ℝ ≃ₜ ℝ) (n : ℤ) (x : ℝ) :
    (f ^ (n + 1)) x = f ((f ^ n) x) := by
  rw [add_comm, zpow_add, zpow_one, mul_apply]

private lemma zpow_sub_one_apply (f : ℝ ≃ₜ ℝ) (n : ℤ) (x : ℝ) :
    (f ^ (n - 1)) x = f⁻¹ ((f ^ n) x) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_apply]

private lemma zpow_strictMono_of_forall_lt (f : ℝ ≃ₜ ℝ) (hf : ∀ x : ℝ, x < f x) (x : ℝ) :
    StrictMono (fun n : ℤ ↦ (f ^ n) x) :=
  strictMono_int_of_lt_succ fun n ↦ by
    rw [zpow_add_one_apply]
    exact hf ((f ^ n) x)

private lemma exists_zpow_mem_Ico (f : ℝ ≃ₜ ℝ) (hf : ∀ x : ℝ, x < f x) (x : ℝ) :
    ∃ n : ℤ, (f ^ n) 0 ≤ x ∧ x < (f ^ (n + 1)) 0 := by
  have htop := tendsto_pow_atTop_of_forall_lt f hf 0
  have hbot := tendsto_inv_pow_atBot_of_forall_lt f hf 0
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htop (x + 1)).exists
  obtain ⟨N₂, hN₂⟩ := (tendsto_atBot.mp hbot (x - 1)).exists
  have hset_ne : {k : ℤ | (f ^ k) 0 ≤ x}.Nonempty := by
    refine ⟨-(N₂ : ℤ), ?_⟩
    change (f ^ (-(N₂ : ℤ))) 0 ≤ x
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    linarith
  have hset_bdd : BddAbove {k : ℤ | (f ^ k) 0 ≤ x} := by
    refine ⟨(N₁ : ℤ), fun k hk ↦ ?_⟩
    by_contra hlt
    have hgt : (N₁ : ℤ) < k := not_le.mp hlt
    have hmono : (f ^ (N₁ : ℤ)) 0 < (f ^ k) 0 := zpow_strictMono_of_forall_lt f hf 0 hgt
    rw [zpow_natCast] at hmono
    have hk' : (f ^ k) 0 ≤ x := hk
    linarith
  let n : ℤ := sSup {k : ℤ | (f ^ k) 0 ≤ x}
  have hn_mem : n ∈ {k : ℤ | (f ^ k) 0 ≤ x} := Int.csSup_mem hset_ne hset_bdd
  have hn1_not : ¬ (f ^ (n + 1)) 0 ≤ x := fun h ↦ by
    have hle : n + 1 ≤ n := le_csSup hset_bdd h
    omega
  exact ⟨n, hn_mem, not_le.mp hn1_not⟩

/-- Any self-homeomorphism $f$ of $\mathbb{R}$ with $x < f(x)$ everywhere is conjugate by an
orientation-preserving self-homeomorphism $h$ to unit translation $x \mapsto x + 1$. -/
theorem exists_conj_addRight_one_of_forall_lt (f : ℝ ≃ₜ ℝ) (hf : ∀ x : ℝ, x < f x) :
    ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧ ∀ x : ℝ, h (f (h.symm x)) = x + 1 := by
  have hstrict : StrictMono f := f.strictMono_of_forall_ne fun y ↦ (hf y).ne'
  have hstrict_zpow : ∀ n : ℤ, StrictMono (f ^ n) := fun n ↦
    (PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff).mp
      ((PaperLib.Homeomorph.orientationPreservingSubgroup ℝ).zpow_mem
        (PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff.mpr hstrict) n)
  have hf0_pos : 0 < f 0 := hf 0
  let k : ℝ → ℝ := fun y ↦ (f ^ ⌊y⌋) (Int.fract y * f 0)
  have hk_add_one : ∀ y : ℝ, k (y + 1) = f (k y) := fun y ↦ by
    dsimp only [k]
    rw [Int.floor_add_one, Int.fract_add_one, zpow_add_one_apply]
  have hk_strictMono : StrictMono k := by
    intro a b hab
    dsimp only [k]
    rcases eq_or_lt_of_le (Int.floor_mono hab.le) with heq | hlt
    · rw [heq]
      have hfr : Int.fract a < Int.fract b := by
        have ha := Int.fract_add_floor a
        have hb := Int.fract_add_floor b
        have hc : (⌊a⌋ : ℝ) = (⌊b⌋ : ℝ) := congrArg Int.cast heq
        linarith
      exact hstrict_zpow ⌊b⌋ (mul_lt_mul_of_pos_right hfr hf0_pos)
    · have ha1 : Int.fract a * f 0 < f 0 := by nlinarith [Int.fract_lt_one a]
      have h1 : (f ^ ⌊a⌋) (Int.fract a * f 0) < (f ^ (⌊a⌋ + 1)) 0 := by
        rw [zpow_add_one, mul_apply]
        exact hstrict_zpow ⌊a⌋ ha1
      have hstep : ⌊a⌋ + 1 ≤ ⌊b⌋ := Int.add_one_le_iff.mpr hlt
      have h2 : (f ^ (⌊a⌋ + 1)) 0 ≤ (f ^ ⌊b⌋) 0 :=
        (zpow_strictMono_of_forall_lt f hf 0).monotone hstep
      have h3 : (f ^ ⌊b⌋) 0 ≤ (f ^ ⌊b⌋) (Int.fract b * f 0) :=
        (hstrict_zpow ⌊b⌋).monotone (mul_nonneg (Int.fract_nonneg b) hf0_pos.le)
      linarith
  have hk_surj : Function.Surjective k := by
    intro x
    obtain ⟨n, hlo, hhi⟩ := exists_zpow_mem_Ico f hf x
    let z : ℝ := (f ^ (-n)) x
    have hz_lo : 0 ≤ z := by
      have := (hstrict_zpow (-n)).monotone hlo
      rwa [← mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, one_apply] at this
    have hz_hi : z < f 0 := by
      have h1 := hstrict_zpow (-n) hhi
      have h2 : (f ^ (-n)) ((f ^ (n + 1)) 0) = f 0 := by
        rw [← mul_apply, ← zpow_add]
        have : -n + (n + 1) = 1 := by ring
        rw [this, zpow_one]
      rwa [h2] at h1
    let t : ℝ := z / f 0
    have ht0 : 0 ≤ t := div_nonneg hz_lo hf0_pos.le
    have ht1 : t < 1 := (div_lt_one hf0_pos).mpr hz_hi
    refine ⟨(n : ℝ) + t, ?_⟩
    dsimp only [k]
    have hfl : ⌊(n : ℝ) + t⌋ = n := by
      rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨ht0, ht1⟩, zero_add]
    have hfr : Int.fract ((n : ℝ) + t) = t := by
      rw [add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    rw [hfl, hfr, div_mul_cancel₀ _ hf0_pos.ne']
    dsimp only [z]
    rw [← mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, one_apply]
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective k hk_strictMono hk_surj
  let h : ℝ ≃ₜ ℝ := e.symm.toHomeomorph
  refine ⟨h, e.symm.strictMono, fun x ↦ ?_⟩
  have hsymm : h.symm x = k x := rfl
  have hk_eq : ∀ y : ℝ, h (k y) = y := fun y ↦ e.symm_apply_apply y
  rw [hsymm, ← hk_add_one x, hk_eq]

/-- Every fixed-point-free self-homeomorphism $f$ of $\mathbb{R}$ is conjugate in
$\mathrm{Homeo}(\mathbb{R})$ to unit translation $x \mapsto x + 1$. -/
theorem exists_conj_addRight_one_of_forall_ne (f : ℝ ≃ₜ ℝ) (hfree : ∀ x : ℝ, f x ≠ x) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ x : ℝ, h (f (h.symm x)) = x + 1 := by
  rcases f.forall_lt_or_forall_gt_of_forall_ne hfree with hlt | hgt
  · obtain ⟨h, -, hconj⟩ := f.exists_conj_addRight_one_of_forall_lt hlt
    exact ⟨h, hconj⟩
  · let f' : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (f.trans (Homeomorph.neg ℝ))
    have hf' : ∀ x : ℝ, x < f' x := fun x ↦ by
      change x < -(f (-x))
      linarith [hgt (-x)]
    obtain ⟨h', -, hconj⟩ := f'.exists_conj_addRight_one_of_forall_lt hf'
    refine ⟨(Homeomorph.neg ℝ).trans h', fun x ↦ ?_⟩
    simpa [f', Homeomorph.trans_apply, Homeomorph.symm_trans_apply, neg_neg] using hconj x

end Homeomorph

/-! ### Free Actions on `ℝ` and Hölder's Dynamical Semi-Conjugacy Theorem -/

namespace Homeomorph

section FreeAction

variable {G : Type*} [Group G]

/-- A group homomorphism $\rho : G \to^* \mathrm{Homeo}(\mathbb{R})$ is a *free action* if no
nontrivial element fixes a point of $\mathbb{R}$. -/
@[expose]
def IsFreeAction (ρ : G →* (ℝ ≃ₜ ℝ)) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ x : ℝ, ρ g x ≠ x

/-- Definitional unfolding of `Homeomorph.IsFreeAction`. -/
theorem isFreeAction_def (ρ : G →* (ℝ ≃ₜ ℝ)) :
    IsFreeAction ρ = ∀ g : G, g ≠ 1 → ∀ x : ℝ, ρ g x ≠ x :=
  rfl

/-- Logical characterization of `Homeomorph.IsFreeAction`. -/
theorem isFreeAction_iff {ρ : G →* (ℝ ≃ₜ ℝ)} :
    IsFreeAction ρ ↔ ∀ g : G, g ≠ 1 → ∀ x : ℝ, ρ g x ≠ x :=
  Iff.rfl

/-- Every free action on $\mathbb{R}$ is faithful (injective). -/
theorem IsFreeAction.injective {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) :
    Function.Injective ρ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  exact hρ g hne 0 (by simp [hg])

/-- Every element of a group acting freely on $\mathbb{R}$ acts by a strictly increasing
homeomorphism. -/
theorem IsFreeAction.strictMono {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) (g : G) :
    StrictMono (ρ g) := by
  by_cases hg : g = 1
  · subst hg; intro a b hab; simpa using hab
  · exact (ρ g).strictMono_of_forall_ne (hρ g hg)

/-- Every element of a group acting freely on $\mathbb{R}$ lies in
`PaperLib.Homeomorph.orientationPreservingSubgroup ℝ`. -/
theorem IsFreeAction.mem_orientationPreservingSubgroup {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ)
    (g : G) : ρ g ∈ PaperLib.Homeomorph.orientationPreservingSubgroup ℝ :=
  PaperLib.Homeomorph.mem_orientationPreservingSubgroup_iff.mpr (hρ.strictMono g)

/-- In a free action on $\mathbb{R}$, orbit ordering at $0$ agrees with pointwise ordering at
every $x \in \mathbb{R}$. -/
theorem IsFreeAction.lt_zero_iff_forall_lt {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ)
    {g₁ g₂ : G} : ρ g₁ 0 < ρ g₂ 0 ↔ ∀ x : ℝ, ρ g₁ x < ρ g₂ x := by
  refine ⟨fun h0 x ↦ ?_, fun hall ↦ hall 0⟩
  have hne : g₁⁻¹ * g₂ ≠ 1 := by
    intro heq
    have : g₁ = g₂ := eq_of_inv_mul_eq_one heq
    subst this
    exact lt_irrefl _ h0
  rcases (ρ (g₁⁻¹ * g₂)).forall_lt_or_forall_gt_of_forall_ne (hρ _ hne) with hlt | hgt
  · have hx := hlt x
    rw [map_mul, map_inv, mul_apply] at hx
    have h1 := hρ.strictMono g₁ hx
    have hcancel : ρ g₁ ((ρ g₁)⁻¹ (ρ g₂ x)) = ρ g₂ x := (ρ g₁).apply_symm_apply (ρ g₂ x)
    rwa [hcancel] at h1
  · exfalso
    have h0' := hgt 0
    rw [map_mul, map_inv, mul_apply] at h0'
    have h1 := hρ.strictMono g₁ h0'
    have hcancel : ρ g₁ ((ρ g₁)⁻¹ (ρ g₂ 0)) = ρ g₂ 0 := (ρ g₁).apply_symm_apply (ρ g₂ 0)
    rw [hcancel] at h1
    linarith

/-- Non-strict pointwise order equivalence in a free action on $\mathbb{R}$. -/
theorem IsFreeAction.le_zero_iff_forall_le {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ)
    {g₁ g₂ : G} : ρ g₁ 0 ≤ ρ g₂ 0 ↔ ∀ x : ℝ, ρ g₁ x ≤ ρ g₂ x := by
  constructor
  · intro h0 x
    rcases eq_or_lt_of_le h0 with heq | hlt
    · have : g₁ = g₂ := by
        by_contra hne
        have hne' : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h)
        have hfix : ρ (g₁⁻¹ * g₂) 0 = 0 := by
          rw [map_mul, map_inv, mul_apply, ← heq]
          exact (ρ g₁).symm_apply_apply 0
        exact hρ _ hne' 0 hfix
      subst this; exact le_rfl
    · exact (hρ.lt_zero_iff_forall_lt.mp hlt x).le
  · intro hall; exact hall 0

/-- Private carrier equipping `G` with the bi-invariant Archimedean linear order induced by a free
action `ρ : G →* (ℝ ≃ₜ ℝ)`. -/
private structure FreeOrderWrap (ρ : G →* (ℝ ≃ₜ ℝ)) where
  val : G

private lemma freeOrder_archimedean_orderHom {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) :
    ∃ φ : G →* Multiplicative ℝ,
      Function.Injective φ ∧ ∀ g₁ g₂ : G, ρ g₁ 0 ≤ ρ g₂ 0 ↔ φ g₁ ≤ φ g₂ := by
  let _ : Group (FreeOrderWrap ρ) :=
    { mul := fun a b ↦ ⟨a.val * b.val⟩
      one := ⟨1⟩
      inv := fun a ↦ ⟨a.val⁻¹⟩
      mul_assoc := fun a b c ↦ by
        cases a; cases b; cases c; exact congrArg FreeOrderWrap.mk (mul_assoc _ _ _)
      one_mul := fun a ↦ by cases a; exact congrArg FreeOrderWrap.mk (one_mul _)
      mul_one := fun a ↦ by cases a; exact congrArg FreeOrderWrap.mk (mul_one _)
      inv_mul_cancel := fun a ↦ by cases a; exact congrArg FreeOrderWrap.mk (inv_mul_cancel _) }
  let e : FreeOrderWrap ρ ≃* G :=
    { toFun := FreeOrderWrap.val
      invFun := FreeOrderWrap.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have h_inj : Function.Injective (fun a : FreeOrderWrap ρ ↦ ρ a.val 0) := by
    intro a b hab
    cases a with | mk g₁ => cases b with | mk g₂ =>
    dsimp only at hab
    have heq : g₁ = g₂ := by
      by_contra hne
      have hne' : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ hne (eq_of_inv_mul_eq_one h)
      have hfix : ρ (g₁⁻¹ * g₂) 0 = 0 := by
        rw [map_mul, map_inv, mul_apply, ← hab]
        exact (ρ g₁).symm_apply_apply 0
      exact hρ _ hne' 0 hfix
    subst heq; rfl
  let _ : LinearOrder (FreeOrderWrap ρ) := LinearOrder.lift' (fun a ↦ ρ a.val 0) h_inj
  have _ : MulLeftMono (FreeOrderWrap ρ) := ⟨fun a b c hbc ↦ by
    change ρ (a.val * b.val) 0 ≤ ρ (a.val * c.val) 0
    rw [map_mul, map_mul, mul_apply, mul_apply]
    exact (hρ.strictMono a.val).monotone hbc⟩
  have _ : MulRightMono (FreeOrderWrap ρ) := ⟨fun a b c hbc ↦ by
    change ρ (b.val * a.val) 0 ≤ ρ (c.val * a.val) 0
    rw [map_mul, map_mul, mul_apply, mul_apply]
    exact hρ.le_zero_iff_forall_le.mp hbc (ρ a.val 0)⟩
  have _ : IsArchimedeanGroup (FreeOrderWrap ρ) := ⟨fun x {y} hy ↦ by
    have hy0 : ρ 1 0 < ρ y.val 0 := hy
    have hy_all : ∀ t : ℝ, t < ρ y.val t := by
      simpa using hρ.lt_zero_iff_forall_lt.mp hy0
    have ht := tendsto_pow_atTop_of_forall_lt (ρ y.val) hy_all 0
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht (ρ x.val 0 + 1)).exists
    refine ⟨n, ?_⟩
    have hpow_val : (y ^ n).val = y.val ^ n := map_pow e y n
    change ρ x.val 0 ≤ ρ (y ^ n).val 0
    rw [hpow_val, map_pow]
    linarith⟩
  obtain ⟨ψ, hψ_inj⟩ := IsArchimedeanGroup.exists_orderMonoidHom_real_injective
    (G := FreeOrderWrap ρ)
  refine ⟨ψ.toMonoidHom.comp e.symm.toMonoidHom, hψ_inj.comp e.symm.injective, fun g₁ g₂ ↦ ?_⟩
  have hstrict : StrictMono ψ := (OrderMonoidHom.strictMono_iff_injective ψ).mpr hψ_inj
  exact (hstrict.le_iff_le (a := ⟨g₁⟩) (b := ⟨g₂⟩)).symm

/-- Every group acting freely on $\mathbb{R}$ by homeomorphisms is commutative. -/
theorem IsFreeAction.mul_comm {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) (g₁ g₂ : G) :
    g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨φ, hφ_inj, -⟩ := freeOrder_archimedean_orderHom hρ
  exact hφ_inj (by rw [map_mul, map_mul, _root_.mul_comm])

private lemma continuous_and_surjective_of_monotone_denseRange {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hdense : DenseRange ψ) : Continuous ψ ∧ Function.Surjective ψ := by
  have hcont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨y₁, hy₁⟩ := hdense.exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr (by linarith : ψ x - ε < ψ x))
    obtain ⟨y₂, hy₂⟩ := hdense.exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr (by linarith : ψ x < ψ x + ε))
    have hy₁_lt : y₁ < x := by
      by_contra h
      exact (hmono (not_lt.mp h)).not_gt hy₁.2
    have hy₂_gt : x < y₂ := by
      by_contra h
      exact (hmono (not_lt.mp h)).not_gt hy₂.1
    refine ⟨min (x - y₁) (y₂ - x), lt_min (by linarith) (by linarith), fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hlt1 : |z - x| < x - y₁ := hz.trans_le (min_le_left _ _)
    have hlt2 : |z - x| < y₂ - x := hz.trans_le (min_le_right _ _)
    have hzy₁ : y₁ ≤ z := by linarith [(abs_lt.mp hlt1).1]
    have hzy₂ : z ≤ y₂ := by linarith [(abs_lt.mp hlt2).2]
    have hψ1 : ψ y₁ ≤ ψ z := hmono hzy₁
    have hψ2 : ψ z ≤ ψ y₂ := hmono hzy₂
    exact abs_lt.mpr ⟨by linarith [hy₁.1], by linarith [hy₂.2]⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x₁, hx₁⟩ := hdense.exists_mem_open (isOpen_Iio (a := y)) ⟨y - 1, by simp⟩
    obtain ⟨x₂, hx₂⟩ := hdense.exists_mem_open (isOpen_Ioi (a := y)) ⟨y + 1, by simp⟩
    have hx₁' : ψ x₁ < y := hx₁
    have hx₂' : y < ψ x₂ := hx₂
    have hx₁₂ : x₁ ≤ x₂ := by
      by_contra h
      have := hmono (not_le.mp h).le
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hx₁₂ hcont.continuousOn ⟨hx₁'.le, hx₂'.le⟩
    exact ⟨x, hx⟩
  exact ⟨hcont, hsurj⟩

/-- **Hölder's Dynamical Semi-Conjugacy Theorem**: for any free action $\rho : G \to^*
\mathrm{Homeo}(\mathbb{R})$, there exist an injective homomorphism $\varphi : G \to^*
\mathrm{Multiplicative}\,\mathbb{R}$ and a continuous, monotone, surjective map $\psi : \mathbb{R}
\to \mathbb{R}$ semi-conjugating $\rho$ to translations:
$\psi(\rho(g)(x)) = \psi(x) + \varphi(g)$ for all $g \in G$ and $x \in \mathbb{R}$. -/
theorem exists_semiconj_addRight_of_isFreeAction {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) :
    ∃ (φ : G →* Multiplicative ℝ) (ψ : ℝ → ℝ),
      Function.Injective φ ∧ Continuous ψ ∧ Monotone ψ ∧ Function.Surjective ψ ∧
      ∀ (g : G) (x : ℝ), ψ (ρ g x) = ψ x + Multiplicative.toAdd (φ g) := by
  by_cases htriv : ∀ g : G, g = 1
  · refine ⟨1, id, fun a b _ ↦ by rw [htriv a, htriv b], continuous_id, monotone_id,
      Function.surjective_id, fun g x ↦ by simp [htriv g]⟩
  · push Not at htriv
    obtain ⟨g_ne, hg_ne⟩ := htriv
    obtain ⟨φ₀, hφ₀_inj, hφ₀_ord⟩ := freeOrder_archimedean_orderHom hρ
    let a : G → ℝ := fun g ↦ Multiplicative.toAdd (φ₀ g)
    have ha_mul : ∀ g₁ g₂ : G, a (g₁ * g₂) = a g₁ + a g₂ := fun g₁ g₂ ↦ by
      dsimp only [a]; rw [map_mul, toAdd_mul]
    have ha_one : a 1 = 0 := by dsimp only [a]; rw [map_one, toAdd_one]
    have ha_inv : ∀ g : G, a g⁻¹ = -a g := fun g ↦ by
      dsimp only [a]; rw [map_inv, toAdd_inv]
    have ha_zpow : ∀ (g : G) (n : ℤ), a (g ^ n) = (n : ℝ) * a g := fun g n ↦ by
      dsimp only [a]; rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
    have ha_le : ∀ g₁ g₂ : G, ρ g₁ 0 ≤ ρ g₂ 0 ↔ a g₁ ≤ a g₂ := fun g₁ g₂ ↦ hφ₀_ord g₁ g₂
    have ha_lt : ∀ g₁ g₂ : G, ρ g₁ 0 < ρ g₂ 0 ↔ a g₁ < a g₂ := fun g₁ g₂ ↦ by
      constructor
      · intro h
        exact lt_of_le_of_ne ((ha_le g₁ g₂).mp h.le) fun heq ↦
          h.ne (by rw [hφ₀_inj (Multiplicative.toAdd.injective heq)])
      · intro h
        exact lt_of_le_of_ne ((ha_le g₁ g₂).mpr h.le) fun heq ↦
          h.ne (congrArg a (hρ.injective (by
            by_contra hne
            have hne' : g₁⁻¹ * g₂ ≠ 1 := fun h1 ↦ hne (congrArg ρ (eq_of_inv_mul_eq_one h1))
            have hfix : ρ (g₁⁻¹ * g₂) 0 = 0 := by
              rw [map_mul, map_inv, mul_apply, ← heq]; exact (ρ g₁).symm_apply_apply 0
            exact hρ _ hne' 0 hfix)))
    have ha_inj : Function.Injective a := Multiplicative.toAdd.injective.comp hφ₀_inj
    have hex_pos : ∃ g : G, 0 < a g := by
      have hne0 : a g_ne ≠ 0 := fun h ↦ hg_ne (ha_inj (h.trans ha_one.symm))
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact ⟨g_ne⁻¹, by rw [ha_inv]; linarith⟩
      · exact ⟨g_ne, hgt⟩
    by_cases hdisc : ∃ g₀ : G, 0 < a g₀ ∧ ∀ g : G, 0 < a g → a g₀ ≤ a g
    · obtain ⟨g₀, hg₀_pos, hg₀_min⟩ := hdisc
      have hg₀_all : ∀ x : ℝ, x < ρ g₀ x := by
        have h0 : ρ 1 0 < ρ g₀ 0 := (ha_lt 1 g₀).mpr (by simpa [ha_one] using hg₀_pos)
        simpa using hρ.lt_zero_iff_forall_lt.mp h0
      obtain ⟨h, hh_mono, hh_conj⟩ := (ρ g₀).exists_conj_addRight_one_of_forall_lt hg₀_all
      have hgen : ∀ g : G, ∃ n : ℤ, g = g₀ ^ n := fun g ↦ by
        let n : ℤ := ⌊a g / a g₀⌋
        refine ⟨n, ?_⟩
        have hrem_nonneg : 0 ≤ a (g * (g₀ ^ n)⁻¹) := by
          rw [ha_mul, ha_inv, ha_zpow]
          have hfl : (n : ℝ) ≤ a g / a g₀ := Int.floor_le _
          have := (le_div_iff₀ hg₀_pos).mp hfl
          linarith
        have hrem_lt : a (g * (g₀ ^ n)⁻¹) < a g₀ := by
          rw [ha_mul, ha_inv, ha_zpow]
          have hfl : a g / a g₀ < (n : ℝ) + 1 := Int.lt_floor_add_one _
          have := (div_lt_iff₀ hg₀_pos).mp hfl
          linarith
        have hrem_zero : a (g * (g₀ ^ n)⁻¹) = 0 := by
          by_contra hne
          have hpos : 0 < a (g * (g₀ ^ n)⁻¹) := lt_of_le_of_ne hrem_nonneg (Ne.symm hne)
          linarith [hg₀_min _ hpos]
        have heq1 : g * (g₀ ^ n)⁻¹ = 1 := ha_inj (hrem_zero.trans ha_one.symm)
        exact eq_of_mul_inv_eq_one heq1
      let φ : G →* Multiplicative ℝ :=
        { toFun := fun g ↦ Multiplicative.ofAdd (a g / a g₀)
          map_one' := by simp [ha_one]
          map_mul' := fun g₁ g₂ ↦ by simp only [ha_mul, add_div, ofAdd_add] }
      have hφ_inj : Function.Injective φ := fun g₁ g₂ h12 ↦ by
        have h' : a g₁ / a g₀ = a g₂ / a g₀ := Multiplicative.ofAdd.injective h12
        exact ha_inj ((div_left_inj₀ hg₀_pos.ne').mp h')
      have hh_zpow : ∀ (n : ℤ) (x : ℝ), h ((ρ g₀ ^ n) x) = h x + (n : ℝ) := fun n ↦ by
        have hstep : ∀ x : ℝ, h (ρ g₀ x) = h x + 1 := fun x ↦ by
          simpa using hh_conj (h x)
        have hstep_inv : ∀ x : ℝ, h ((ρ g₀)⁻¹ x) = h x - 1 := fun x ↦ by
          have := hstep ((ρ g₀)⁻¹ x)
          have hcancel : ρ g₀ ((ρ g₀)⁻¹ x) = x := (ρ g₀).apply_symm_apply x
          rw [hcancel] at this
          linarith
        intro x
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [zpow_add_one_apply, hstep, ih]
          push_cast; ring
        | pred k ih =>
          rw [zpow_sub_one_apply, hstep_inv, ih]
          push_cast; ring
      refine ⟨φ, h, hφ_inj, h.continuous, hh_mono.monotone, h.surjective, fun g x ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hgen g
      have hval : Multiplicative.toAdd (φ (g₀ ^ n)) = (n : ℝ) := by
        change a (g₀ ^ n) / a g₀ = (n : ℝ)
        rw [ha_zpow, mul_div_cancel_right₀ _ hg₀_pos.ne']
      rw [hval, map_zpow, hh_zpow]
    · push Not at hdisc
      have hsmall : ∀ ε : ℝ, 0 < ε → ∃ g : G, 0 < a g ∧ a g < ε := by
        intro ε hε
        obtain ⟨g₁, hg₁⟩ := hex_pos
        have hhalf : ∀ g : G, 0 < a g → ∃ g' : G, 0 < a g' ∧ a g' ≤ a g / 2 := fun g hg ↦ by
          obtain ⟨h, hh_pos, hh_lt⟩ := hdisc g hg
          rcases le_total (a h) (a g / 2) with hle | hge
          · exact ⟨h, hh_pos, hle⟩
          · refine ⟨g * h⁻¹, ?_, ?_⟩
            · rw [ha_mul, ha_inv]; linarith
            · rw [ha_mul, ha_inv]; linarith
        have hiter : ∀ n : ℕ, ∃ g : G, 0 < a g ∧ a g ≤ a g₁ / (2 : ℝ) ^ n := by
          intro n
          induction n with
          | zero => exact ⟨g₁, hg₁, by simp⟩
          | succ n ih =>
            obtain ⟨g, hg_pos, hg_le⟩ := ih
            obtain ⟨g', hg'_pos, hg'_le⟩ := hhalf g hg_pos
            refine ⟨g', hg'_pos, hg'_le.trans ?_⟩
            rw [pow_succ, ← div_div]
            exact div_le_div_of_nonneg_right hg_le (by norm_num)
        have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp hpow_top (a g₁ / ε + 1)).exists
        obtain ⟨g, hg_pos, hg_le⟩ := hiter n
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hlt_eps : a g₁ / (2 : ℝ) ^ n < ε := by
          rw [div_lt_iff₀ hpow_pos]
          have h1 : a g₁ / ε < (2 : ℝ) ^ n := by linarith
          have h2 := (div_lt_iff₀ hε).mp h1
          linarith
        exact ⟨g, hg_pos, hg_le.trans_lt hlt_eps⟩
      have hdense_a : DenseRange a := by
        rw [Metric.denseRange_iff]
        intro y ε hε
        obtain ⟨g, hg_pos, hg_lt⟩ := hsmall ε hε
        let n : ℤ := ⌊y / a g⌋
        refine ⟨g ^ n, ?_⟩
        rw [Real.dist_eq, ha_zpow]
        have hfl1 : (n : ℝ) * a g ≤ y := (le_div_iff₀ hg_pos).mp (Int.floor_le _)
        have hfl2 : y < ((n : ℝ) + 1) * a g := (div_lt_iff₀ hg_pos).mp (Int.lt_floor_add_one _)
        rw [abs_of_nonneg (by linarith)]
        linarith
      obtain ⟨g_pos, hg_pos⟩ := hex_pos
      have hg_all : ∀ x : ℝ, x < ρ g_pos x := by
        have h0 : ρ 1 0 < ρ g_pos 0 := (ha_lt 1 g_pos).mpr (by simpa [ha_one] using hg_pos)
        simpa using hρ.lt_zero_iff_forall_lt.mp h0
      let S : ℝ → Set ℝ := fun x ↦ {r : ℝ | ∃ g : G, ρ g 0 ≤ x ∧ a g = r}
      have hS_ne : ∀ x : ℝ, (S x).Nonempty := fun x ↦ by
        obtain ⟨n, hn⟩ := (tendsto_atBot.mp
          (tendsto_inv_pow_atBot_of_forall_lt (ρ g_pos) hg_all 0) x).exists
        refine ⟨a (g_pos⁻¹ ^ n), g_pos⁻¹ ^ n, ?_, rfl⟩
        simpa only [map_pow, map_inv] using hn
      have hS_bdd : ∀ x : ℝ, BddAbove (S x) := fun x ↦ by
        obtain ⟨n, hn⟩ := (tendsto_atTop.mp
          (tendsto_pow_atTop_of_forall_lt (ρ g_pos) hg_all 0) x).exists
        refine ⟨a (g_pos ^ n), ?_⟩
        rintro r ⟨g, hg_le, rfl⟩
        exact (ha_le g (g_pos ^ n)).mp (hg_le.trans (by simpa only [map_pow] using hn))
      let ψ : ℝ → ℝ := fun x ↦ sSup (S x)
      have hψ_mono : Monotone ψ := fun x y hxy ↦
        csSup_le_csSup (hS_bdd y) (hS_ne x) fun r ⟨g, hg, hr⟩ ↦ ⟨g, hg.trans hxy, hr⟩
      have hψ_eval : ∀ g : G, ψ (ρ g 0) = a g := fun g ↦ by
        apply le_antisymm
        · exact csSup_le (hS_ne (ρ g 0)) fun r ⟨h, hh, hr⟩ ↦ hr ▸ (ha_le h g).mp hh
        · exact le_csSup (hS_bdd (ρ g 0)) ⟨g, le_rfl, rfl⟩
      have hψ_semi : ∀ (g : G) (x : ℝ), ψ (ρ g x) = ψ x + a g := fun g x ↦ by
        have hset : S (ρ g x) = (fun r ↦ r + a g) '' S x := by
          ext r
          simp only [S, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · rintro ⟨h, hh, rfl⟩
            refine ⟨a (g⁻¹ * h), ⟨g⁻¹ * h, ?_, rfl⟩, ?_⟩
            · have h1 := (hρ.strictMono g⁻¹).monotone hh
              simpa [map_mul, map_inv] using h1
            · rw [ha_mul, ha_inv]; ring
          · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
            refine ⟨g * h, ?_, ?_⟩
            · rw [map_mul, mul_apply]
              exact (hρ.strictMono g).monotone hh
            · rw [ha_mul, add_comm]
        dsimp only [ψ]
        rw [hset]
        apply le_antisymm
        · refine csSup_le ((hS_ne x).image _) ?_
          rintro _ ⟨r, hr, rfl⟩
          linarith [le_csSup (hS_bdd x) hr]
        · have hle : sSup (S x) ≤ sSup ((fun r ↦ r + a g) '' S x) - a g := by
            refine csSup_le (hS_ne x) fun r hr ↦ ?_
            have h1 : r + a g ≤ sSup ((fun r ↦ r + a g) '' S x) :=
              le_csSup (hset ▸ hS_bdd (ρ g x)) ⟨r, hr, rfl⟩
            linarith
          linarith
      have hdense_ψ : DenseRange ψ := by
        refine hdense_a.mono ?_
        rintro _ ⟨g, rfl⟩
        exact ⟨ρ g 0, hψ_eval g⟩
      obtain ⟨hcont, hsurj⟩ := continuous_and_surjective_of_monotone_denseRange hψ_mono hdense_ψ
      exact ⟨φ₀, ψ, hφ₀_inj, hcont, hψ_mono, hsurj, hψ_semi⟩

/-- Additive-function corollary of Hölder's dynamical semi-conjugacy theorem: there exist an
injective additive homomorphism $\varphi : G \to \mathbb{R}$ and a continuous, monotone, surjective
$\psi : \mathbb{R} \to \mathbb{R}$ satisfying $\psi(\rho(g)(x)) = \psi(x) + \varphi(g)$. -/
theorem exists_addHom_semiconj_of_isFreeAction {ρ : G →* (ℝ ≃ₜ ℝ)} (hρ : IsFreeAction ρ) :
    ∃ (φ : G → ℝ) (ψ : ℝ → ℝ),
      (∀ g₁ g₂ : G, φ (g₁ * g₂) = φ g₁ + φ g₂) ∧
      Function.Injective φ ∧ Continuous ψ ∧ Monotone ψ ∧ Function.Surjective ψ ∧
      ∀ (g : G) (x : ℝ), ψ (ρ g x) = ψ x + φ g := by
  obtain ⟨φ₀, ψ, hφ_inj, hcont, hmono, hsurj, hsemi⟩ := exists_semiconj_addRight_of_isFreeAction hρ
  exact ⟨fun g ↦ Multiplicative.toAdd (φ₀ g), ψ,
    fun g₁ g₂ ↦ by dsimp only; rw [map_mul, toAdd_mul],
    Multiplicative.toAdd.injective.comp hφ_inj, hcont, hmono, hsurj, hsemi⟩

end FreeAction

/-! ### Concrete Free and Non-Free Action Witnesses -/

section Witnesses

/-- The canonical translation action `Multiplicative ℝ →* (ℝ ≃ₜ ℝ)` sending `a` to
`x ↦ x + a`. -/
@[expose]
def addRightHom : Multiplicative ℝ →* (ℝ ≃ₜ ℝ) where
  toFun a := Homeomorph.addRight (Multiplicative.toAdd a)
  map_one' := by ext x; simp
  map_mul' a b := by
    ext x
    change x + (Multiplicative.toAdd a + Multiplicative.toAdd b) =
      x + Multiplicative.toAdd b + Multiplicative.toAdd a
    ring

/-- Definitional unfolding of `Homeomorph.addRightHom`. -/
theorem addRightHom_def (a : Multiplicative ℝ) :
    addRightHom a = Homeomorph.addRight (Multiplicative.toAdd a) :=
  rfl

/-- Pointwise evaluation of `Homeomorph.addRightHom`. -/
@[simp, grind =]
theorem addRightHom_apply (a : Multiplicative ℝ) (x : ℝ) :
    addRightHom a x = x + Multiplicative.toAdd a :=
  rfl

/-- Positive witness: the translation action of $\mathbb{R}$ on itself is free. -/
theorem isFreeAction_addRightHom : IsFreeAction addRightHom := by
  intro a ha x hx
  simp only [addRightHom_apply, add_eq_left] at hx
  exact ha (Multiplicative.toAdd.injective (hx.trans toAdd_one.symm))

/-- Negative witness: the reflection action
`Diffeomorph.toHomeomorphHom.comp PaperLib.Homeomorph.unitsIntSmoothHomReal` of
$\mathbb{Z}^\times$ on $\mathbb{R}$ is not free (the reflection fixes $0$). -/
theorem not_isFreeAction_unitsIntSmoothHomReal :
    ¬ IsFreeAction
        (Diffeomorph.toHomeomorphHom.comp PaperLib.Homeomorph.unitsIntSmoothHomReal) := by
  intro hfree
  exact hfree (-1 : ℤˣ) (by decide) 0
    (by simp [PaperLib.Homeomorph.unitsIntSmoothHomReal_apply])

end Witnesses

end Homeomorph

/-! ### Open Subsets and Connected Components of `ℝ` -/

namespace Real

/-- Every pairwise disjoint family of nonempty open subsets of $\mathbb{R}$ is countable. -/
theorem countable_of_pairwiseDisjoint_nonempty_isOpen {ι : Type*} {U : ι → Set ℝ}
    (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint U)) : Countable ι := by
  have hrat : ∀ i : ι, ∃ q : ℚ, (q : ℝ) ∈ U i := fun i ↦
    Rat.denseRange_cast.exists_mem_open (hopen i) (hne i)
  let f : ι → ℚ := fun i ↦ Classical.choose (hrat i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hi : (f i : ℝ) ∈ U i := Classical.choose_spec (hrat i)
    have hj : (f j : ℝ) ∈ U j := Classical.choose_spec (hrat j)
    rw [hij] at hi
    exact Set.disjoint_left.mp (hdisj hne_ij) hi hj
  exact hf_inj.countable

private noncomputable def homeomorphIoi (a : ℝ) : ℝ ≃ₜ Ioi a where
  toFun t := ⟨a + Real.exp t, by change a < a + Real.exp t; linarith [Real.exp_pos t]⟩
  invFun x := Real.log (x.val - a)
  left_inv t := by simp
  right_inv x := Subtype.ext (by
    have hx : 0 < x.val - a := sub_pos.mpr x.property
    simp [Real.exp_log hx])
  continuous_toFun := (continuous_const.add Real.continuous_exp).subtype_mk _
  continuous_invFun := Real.continuousOn_log.comp_continuous
    (continuous_subtypeVal.sub continuous_const) fun x ↦ (sub_pos.mpr x.property).ne'

private noncomputable def homeomorphIio (b : ℝ) : ℝ ≃ₜ Iio b where
  toFun t := ⟨b - Real.exp (-t), by change b - Real.exp (-t) < b; linarith [Real.exp_pos (-t)]⟩
  invFun x := -Real.log (b - x.val)
  left_inv t := by simp
  right_inv x := Subtype.ext (by
    have hx : 0 < b - x.val := sub_pos.mpr x.property
    simp [Real.exp_log hx])
  continuous_toFun := (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).subtype_mk _
  continuous_invFun := (Real.continuousOn_log.comp_continuous
    (continuous_const.sub continuous_subtypeVal) fun x ↦ by
      change b - x.val ≠ 0
      exact (sub_pos.mpr x.property).ne').neg

private noncomputable def homeomorphIoo {a b : ℝ} (hab : a < b) : ℝ ≃ₜ Ioo a b where
  toFun t :=
    ⟨a + (b - a) * (1 + Real.exp (-t))⁻¹, by
      have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hden : 1 < 1 + Real.exp (-t) := by linarith
      have hinv_pos : 0 < (1 + Real.exp (-t))⁻¹ := inv_pos.mpr (by linarith)
      have hinv_lt : (1 + Real.exp (-t))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hden
      have hba : 0 < b - a := sub_pos.mpr hab
      exact ⟨by nlinarith [hba], by nlinarith [hba]⟩⟩
  invFun x := Real.log ((x.val - a) / (b - x.val))
  left_inv t := by
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hden : 0 < 1 + Real.exp (-t) := by linarith
    have hba : 0 < b - a := sub_pos.mpr hab
    have hcalc : (a + (b - a) * (1 + Real.exp (-t))⁻¹ - a) /
        (b - (a + (b - a) * (1 + Real.exp (-t))⁻¹)) = Real.exp t := by
      have hnum : a + (b - a) * (1 + Real.exp (-t))⁻¹ - a = (b - a) * (1 + Real.exp (-t))⁻¹ := by
        ring
      have hden_eq : b - (a + (b - a) * (1 + Real.exp (-t))⁻¹) =
          (b - a) * (Real.exp (-t) * (1 + Real.exp (-t))⁻¹) := by
        field_simp [hden.ne']; ring
      rw [hnum, hden_eq, Real.exp_neg]
      field_simp [hba.ne', hden.ne', (Real.exp_pos t).ne']
    change Real.log ((a + (b - a) * (1 + Real.exp (-t))⁻¹ - a) /
      (b - (a + (b - a) * (1 + Real.exp (-t))⁻¹))) = t
    rw [hcalc, Real.log_exp]
  right_inv x := Subtype.ext (by
    have hxa : 0 < x.val - a := sub_pos.mpr x.property.1
    have hbx : 0 < b - x.val := sub_pos.mpr x.property.2
    have hba : 0 < b - a := sub_pos.mpr hab
    change a + (b - a) * (1 + Real.exp (-(Real.log ((x.val - a) / (b - x.val)))))⁻¹ = x.val
    rw [Real.exp_neg, Real.exp_log (div_pos hxa hbx), inv_div]
    field_simp [hxa.ne', hbx.ne', hba.ne']
    ring)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add (continuous_const.mul ?_)
    refine (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀ fun t ↦ ?_
    change 1 + Real.exp (-t) ≠ 0
    linarith [Real.exp_pos (-t)]
  continuous_invFun := Real.continuousOn_log.comp_continuous
    ((continuous_subtypeVal.sub continuous_const).div
      (continuous_const.sub continuous_subtypeVal) fun x ↦ (sub_pos.mpr x.property.2).ne')
    fun x ↦ (div_pos (sub_pos.mpr x.property.1) (sub_pos.mpr x.property.2)).ne'

/-- Every nonempty open connected subset of $\mathbb{R}$ is one of `univ`, `Ioi a`, `Iio b`, or
`Ioo a b` with `a < b`. -/
theorem eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected {S : Set ℝ}
    (hopen : IsOpen S) (hconn : IsConnected S) :
    S = univ ∨ (∃ a : ℝ, S = Ioi a) ∨ (∃ b : ℝ, S = Iio b) ∨
      (∃ a b : ℝ, a < b ∧ S = Ioo a b) := by
  have hord : S.OrdConnected := hconn.isPreconnected.ordConnected
  by_cases hbelow : BddBelow S <;> by_cases habove : BddAbove S
  · right; right; right
    set a := sInf S
    set b := sSup S
    have hsub : S ⊆ Ioo a b := fun x hx ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hx1 : x - ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]; linarith)
      have hx2 : x + ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
          abs_of_pos (half_pos hε)]; linarith)
      have ha_lt : a < x := (csInf_le hbelow hx1).trans_lt (by linarith)
      have hb_lt : x < b := (by linarith : x < x + ε / 2).trans_le (le_csSup habove hx2)
      exact ⟨ha_lt, hb_lt⟩
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    have hab : a < b := (hsub hx₀).1.trans (hsub hx₀).2
    refine ⟨a, b, hab, Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
    obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hconn.nonempty hx.1
    obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hconn.nonempty hx.2
    exact hord.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
  · right; left
    set a := sInf S
    refine ⟨a, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hx1 : x - ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]; linarith)
      exact (csInf_le hbelow hx1).trans_lt (by linarith)
    · obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hconn.nonempty hx
      rw [bddAbove_def] at habove; push Not at habove
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := habove x
      exact hord.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
  · right; right; left
    set b := sSup S
    refine ⟨b, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hx2 : x + ε / 2 ∈ S := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
          abs_of_pos (half_pos hε)]; linarith)
      exact (by linarith : x < x + ε / 2).trans_le (le_csSup habove hx2)
    · rw [bddBelow_def] at hbelow; push Not at hbelow
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := hbelow x
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hconn.nonempty hx
      exact hord.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
  · left
    ext x
    simp only [mem_univ, iff_true]
    rw [bddBelow_def] at hbelow; push Not at hbelow
    rw [bddAbove_def] at habove; push Not at habove
    obtain ⟨y₁, hy₁, hy₁_lt⟩ := hbelow x
    obtain ⟨y₂, hy₂, hy₂_gt⟩ := habove x
    exact hord.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩

/-- Every connected component of an open subset of $\mathbb{R}$ is orientation-preservingly
homeomorphic to $\mathbb{R}$. -/
theorem exists_homeomorph_connectedComponentIn_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ}
    (hx : x ∈ U) :
    ∃ e : ℝ ≃ₜ connectedComponentIn U x, StrictMono (fun t ↦ (e t : ℝ)) := by
  set C := connectedComponentIn U x
  have hC_open : IsOpen C := hU.connectedComponentIn
  have hC_conn : IsConnected C :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  rcases eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected hC_open hC_conn with
    hEq | ⟨a, hEq⟩ | ⟨b, hEq⟩ | ⟨a, b, hab, hEq⟩
  · refine ⟨(Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr hEq.symm), fun s t hst ↦ hst⟩
  · refine ⟨(homeomorphIoi a).trans (Homeomorph.setCongr hEq.symm), fun s t hst ↦ ?_⟩
    change a + Real.exp s < a + Real.exp t
    linarith [Real.exp_strictMono hst]
  · refine ⟨(homeomorphIio b).trans (Homeomorph.setCongr hEq.symm), fun s t hst ↦ ?_⟩
    change b - Real.exp (-s) < b - Real.exp (-t)
    linarith [Real.exp_strictMono (neg_lt_neg hst)]
  · refine ⟨(homeomorphIoo hab).trans (Homeomorph.setCongr hEq.symm), fun s t hst ↦ ?_⟩
    change a + (b - a) * (1 + Real.exp (-s))⁻¹ < a + (b - a) * (1 + Real.exp (-t))⁻¹
    have hexp : Real.exp (-t) < Real.exp (-s) := Real.exp_strictMono (neg_lt_neg hst)
    have hpos : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
    have hinv : (1 + Real.exp (-s))⁻¹ < (1 + Real.exp (-t))⁻¹ :=
      inv_strictAnti₀ hpos (by linarith)
    have hba : 0 < b - a := sub_pos.mpr hab
    nlinarith [hba]

end Real

end
