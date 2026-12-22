module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiDensity
public import PaperLib.Analysis.StokesOseenExterior.BogovskiiDual

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Continuous $L^q \to W_0^{1,q}$ Extension and Strictly Linear Lift on Spherical Shells

This module extends the smooth glued annular Bogovskii operator `bogovskiiAnnCl` from
$C_{c,0}^\infty(A)$ to the full zero-mean Lebesgue space $L^q_0(A)$ ($1 < q < \infty$) by density
and completeness of `Lp`, constructs a strictly $\mathbb{C}$-linear pointwise representative
agreeing identically with `bogovskiiAnnCl` on $C_{c,0}^\infty(A)$ and vanishing outside $A$, and
packages its $W_0^{1,q}$ bounds, divergence, smooth-approximation identification, and adjoint
pairing.

## Main declarations

* `TauCeti.PDE.AnnularStarCover.exists_bogovskiiAnnExt`: existence of the strictly linear extended
  annular Bogovskii operator with $W_0^{1,q}$ bounds, divergence, $C_c^\infty(A)$ preservation,
  smooth-approximation identification, and adjoint pairing.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

namespace AnnularStarCover

open PaperLib.Analysis.StokesOseenExterior

variable {R₁ R₂ : ℝ} (d : AnnularStarCover R₁ R₂)

private lemma memLp_bogovskiiAnnCl_and_grad {q : ℝ} {f : Euclid3 → ℂ} (hf : ContDiff ℝ ∞ f) :
    MemLp (d.bogovskiiAnnCl f) (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)) ∧
    MemLp (classicalGradVec3C (d.bogovskiiAnnCl f)) (ENNReal.ofReal q)
      (volume.restrict (sphericalShell 3 R₁ R₂)) := by
  have hA_bdd : Bornology.IsBounded (sphericalShell 3 R₁ R₂) :=
    isBounded_ball.subset (sphericalShell_subset_ball 3 R₁ R₂)
  have hbu_cd : ContDiff ℝ ∞ (d.bogovskiiAnnCl f) := d.contDiff_bogovskiiAnnCl hf
  have hgrad_cont : Continuous (classicalGradVec3C (d.bogovskiiAnnCl f)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ)).comp
      (continuous_pi fun jk ↦ ?_)
    have hcdj : ContDiff ℝ ∞ (fun y : Euclid3 ↦ d.bogovskiiAnnCl f y jk.1) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) jk.1).contDiff.comp hbu_cd
    have hre : Continuous (partialDerivReal jk.2 (fun y ↦ (d.bogovskiiAnnCl f y jk.1).re)) :=
      (contDiff_partialDerivReal jk.2 (Complex.reCLM.contDiff.comp hcdj)).continuous
    have him : Continuous (partialDerivReal jk.2 (fun y ↦ (d.bogovskiiAnnCl f y jk.1).im)) :=
      (contDiff_partialDerivReal jk.2 (Complex.imCLM.contDiff.comp hcdj)).continuous
    exact (Complex.continuous_ofReal.comp hre).add
      (continuous_const.mul (Complex.continuous_ofReal.comp him))
  exact ⟨memLp_restrict_of_continuous_of_isBounded hA_bdd hbu_cd.continuous _,
    memLp_restrict_of_continuous_of_isBounded hA_bdd hgrad_cont _⟩

/-- Continuous $L^q \to W_0^{1,q}$ extension of `bogovskiiAnnCl` to $L^q_0(A)$ via density and
completeness of `Lp`, together with a strictly $\mathbb{C}$-linear pointwise representative,
exact agreement on $C_{c,0}^\infty(A)$, general smooth-approximation identification, and
formal adjoint pairing against smooth fields $\Psi$. -/
theorem exists_bogovskiiAnnExt {q : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hq : 1 < q) :
    let A := sphericalShell 3 R₁ R₂
    let p := ENNReal.ofReal q
    let μA := volume.restrict A
    ∃ (C₁ : ℝ) (B : (Euclid3 → ℂ) → Euclid3 → Vec3C),
      0 < C₁ ∧
      (∀ (c₁ c₂ : ℂ) (h₁ h₂ : Euclid3 → ℂ),
        IsZeroMeanOn A h₁ → IsZeroMeanOn A h₂ →
        MemLp h₁ p μA → MemLp h₂ p μA →
        B (c₁ • h₁ + c₂ • h₂) = c₁ • B h₁ + c₂ • B h₂) ∧
      (∀ h : Euclid3 → ℂ, IsZeroMeanOn A h → MemLp h p μA →
        (∀ x ∉ A, B h x = 0) ∧
        ∃ DBh : Euclid3 → Mat3C,
          HasZeroDirichletTraceOn A q (B h) DBh ∧
          (∀ᵐ x ∂μA, divOfGrad (DBh x) = h x) ∧
          MemLp (B h) p μA ∧
          MemLp DBh p μA ∧
          lpNorm (B h) p μA + lpNorm DBh p μA ≤ C₁ * lpNorm h p μA ∧
          (∀ f : ℕ → Euclid3 → ℂ, (∀ n, ContDiff ℝ ∞ (f n)) →
            Tendsto (fun n ↦ eLpNorm (A.indicator h - f n) p volume) atTop (𝓝 0) →
            Tendsto (fun n ↦ eLpNorm (B h - d.bogovskiiAnnCl (f n)) p μA) atTop (𝓝 0) ∧
            Tendsto (fun n ↦ eLpNorm (DBh - classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA)
              atTop (𝓝 0))) ∧
      (∀ h : Euclid3 → ℂ,
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).re) →
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).im) →
        IsZeroMeanOn A h →
        B h = d.bogovskiiAnnCl h ∧ IsSmoothCompactVec3TestOn A (B h)) ∧
      (∀ (h : Euclid3 → ℂ) (Ψ : Euclid3 → Vec3C),
        IsZeroMeanOn A h → MemLp h p μA → ContDiff ℝ ∞ Ψ →
        ∫ x in A, ∑ j : Fin 3, B h x j * Ψ x j =
          ∫ y in A, h y * d.bogovskiiAnnAdj Ψ y) := by
  let A : Set Euclid3 := sphericalShell 3 R₁ R₂
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let μA : Measure Euclid3 := volume.restrict A
  have hA_open : IsOpen A := isOpen_sphericalShell 3 R₁ R₂
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hA_fin : volume A < ⊤ := volume_sphericalShell_lt_top 3 R₁ R₂
  have hA_bdd : Bornology.IsBounded A :=
    isBounded_ball.subset (sphericalShell_subset_ball 3 R₁ R₂)
  have hbump_supp : IsSmoothCompactSupportedOn A (d.bump d.root) :=
    ⟨d.hasCompactSupport_bump d.root, d.hbump_cd d.root,
      (d.hbump_supp d.root).trans ((d.hB_sub d.root).trans (d.hU_sub d.root))⟩
  have hbump_int : ∫ y : Euclid3, d.bump d.root y = 1 := d.hbump_int d.root
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hR₂ : 0 < R₂ + 1 := by linarith
  obtain ⟨C₁₀, hC₁₀_pos, hW1⟩ := d.exists_eLpNorm_bogovskiiAnnCl_W1_le hq hR₂
  let C₁ : ℝ := 2 * C₁₀
  have hC₁_pos : 0 < C₁ := by positivity
  have hW1_sum : ∀ {f : Euclid3 → ℂ}, ContDiff ℝ ∞ f →
      eLpNorm (d.bogovskiiAnnCl f) p μA +
        eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl f)) p μA ≤
        ENNReal.ofReal C₁ * eLpNorm f p volume := fun {f} hf ↦ by
    calc _ ≤ eLpNorm (d.bogovskiiAnnCl f) p volume +
          eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl f)) p volume :=
        add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ ENNReal.ofReal C₁₀ * eLpNorm f p volume +
          ENNReal.ofReal C₁₀ * eLpNorm f p volume := add_le_add (hW1 f hf).1 (hW1 f hf).2
      _ = ENNReal.ofReal C₁ * eLpNorm f p volume := by
        rw [← add_mul, ← ENNReal.ofReal_add hC₁₀_pos.le hC₁₀_pos.le, ← two_mul]
  have hW1_sub : ∀ {f₁ f₂ : Euclid3 → ℂ},
      ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      eLpNorm (d.bogovskiiAnnCl f₁ - d.bogovskiiAnnCl f₂) p μA +
        eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl f₁) -
          classicalGradVec3C (d.bogovskiiAnnCl f₂)) p μA ≤
        ENNReal.ofReal C₁ * eLpNorm (f₁ - f₂) p volume := fun {f₁ f₂} hf₁ hf₂ ↦ by
    have hdiff_eq : f₁ - f₂ = (1 : ℂ) • f₁ + (-1 : ℂ) • f₂ := by ext x; simp; ring
    have hlin : d.bogovskiiAnnCl f₁ - d.bogovskiiAnnCl f₂ = d.bogovskiiAnnCl (f₁ - f₂) := by
      rw [hdiff_eq, d.bogovskiiAnnCl_linear 1 (-1) hf₁.continuous hf₂.continuous]
      ext x j; simp; ring
    have hglin : classicalGradVec3C (d.bogovskiiAnnCl f₁) -
        classicalGradVec3C (d.bogovskiiAnnCl f₂) =
        classicalGradVec3C (d.bogovskiiAnnCl (f₁ - f₂)) := by
      rw [← hlin]
      have heq : d.bogovskiiAnnCl f₁ - d.bogovskiiAnnCl f₂ =
          (1 : ℂ) • d.bogovskiiAnnCl f₁ + (-1 : ℂ) • d.bogovskiiAnnCl f₂ := by
        ext x j; simp; ring
      rw [heq, classicalGradVec3C_linear 1 (-1) (d.contDiff_bogovskiiAnnCl hf₁)
        (d.contDiff_bogovskiiAnnCl hf₂)]
      ext x ij; simp; ring
    rw [hlin, hglin]
    exact hW1_sum (hf₁.sub hf₂)
  have hexists_lim : ∀ {h : Euclid3 → ℂ} {f : ℕ → Euclid3 → ℂ},
      (∀ n, ContDiff ℝ ∞ (f n)) →
      Tendsto (fun n ↦ eLpNorm (A.indicator h - f n) p volume) atTop (𝓝 0) →
      ∃ (u : Lp Vec3C p μA) (Du : Lp Mat3C p μA),
        Tendsto (fun n ↦ eLpNorm ((u : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f n)) p μA)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((Du : Euclid3 → Mat3C) -
          classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA) atTop (𝓝 0) := by
    intro h f hf hftend
    let un : ℕ → Lp Vec3C p μA :=
      fun n ↦ (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hf n)).1.toLp (d.bogovskiiAnnCl (f n))
    let Dun : ℕ → Lp Mat3C p μA := fun n ↦
      (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hf n)).2.toLp
        (classicalGradVec3C (d.bogovskiiAnnCl (f n)))
    have hcauchy_pair : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        dist (un m) (un n) < ε ∧ dist (Dun m) (Dun n) < ε := by
      intro ε hε
      let δ : ℝ := ε / (2 * C₁)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hev : ∀ᶠ n in atTop, eLpNorm (A.indicator h - f n) p volume < ENNReal.ofReal δ :=
        hftend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hfnm : eLpNorm (f m - f n) p volume < ENNReal.ofReal (2 * δ) := by
        have heq : f m - f n = (f m - A.indicator h) + (A.indicator h - f n) := by ext x; simp
        rw [heq]
        calc eLpNorm ((f m - A.indicator h) + (A.indicator h - f n)) p volume
            ≤ eLpNorm (f m - A.indicator h) p volume +
                eLpNorm (A.indicator h - f n) p volume := eLpNorm_add_le hp1
          _ = eLpNorm (A.indicator h - f m) p volume +
                eLpNorm (A.indicator h - f n) p volume := by rw [eLpNorm_sub_comm]
          _ < ENNReal.ofReal δ + ENNReal.ofReal δ := ENNReal.add_lt_add (hN m hm) (hN n hn)
          _ = ENNReal.ofReal (2 * δ) := by
              rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
      have hsum : eLpNorm (d.bogovskiiAnnCl (f m) - d.bogovskiiAnnCl (f n)) p μA +
          eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (f m)) -
            classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA < ENNReal.ofReal ε := by
        calc _ ≤ ENNReal.ofReal C₁ * eLpNorm (f m - f n) p volume := hW1_sub (hf m) (hf n)
          _ < ENNReal.ofReal C₁ * ENNReal.ofReal (2 * δ) := by
              rw [mul_comm (ENNReal.ofReal C₁), mul_comm (ENNReal.ofReal C₁)]
              exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hC₁_pos).ne'
                ENNReal.ofReal_ne_top hfnm
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_mul hC₁_pos.le]
              congr 1; dsimp only [δ]; field_simp [hC₁_pos.ne']
      have hu_lt : edist (un m) (un n) < ENNReal.ofReal ε := by
        rw [Lp.edist_toLp_toLp]
        exact lt_of_le_of_lt le_self_add hsum
      have hDu_lt : edist (Dun m) (Dun n) < ENNReal.ofReal ε := by
        rw [Lp.edist_toLp_toLp]
        exact lt_of_le_of_lt le_add_self hsum
      exact ⟨by
          rw [dist_edist, ← ENNReal.toReal_ofReal hε.le]
          exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hu_lt,
        by
          rw [dist_edist, ← ENNReal.toReal_ofReal hε.le]
          exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hDu_lt⟩
    have hcu : CauchySeq un := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy_pair ε hε
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).1⟩
    have hcDu : CauchySeq Dun := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy_pair ε hε
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).2⟩
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcu
    obtain ⟨Du, hDu⟩ := cauchySeq_tendsto_of_complete hcDu
    have hconv_u : Tendsto (fun n ↦
        eLpNorm ((u : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f n)) p μA) atTop (𝓝 0) := by
      have heq : (fun n ↦ eLpNorm ((u : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f n)) p μA) =
          fun n ↦ ENNReal.ofReal (dist u (un n)) := by
        ext n
        rw [← edist_dist, Lp.edist_def]
        exact eLpNorm_congr_ae (EventuallyEq.rfl.sub
          (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hf n)).1.coeFn_toLp.symm)
      rw [heq]
      have hd : Tendsto (fun n ↦ dist u (un n)) atTop (𝓝 0) := by
        simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hu
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
    have hconv_Du : Tendsto (fun n ↦ eLpNorm ((Du : Euclid3 → Mat3C) -
        classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA) atTop (𝓝 0) := by
      have heq : (fun n ↦ eLpNorm ((Du : Euclid3 → Mat3C) -
            classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA) =
          fun n ↦ ENNReal.ofReal (dist Du (Dun n)) := by
        ext n
        rw [← edist_dist, Lp.edist_def]
        exact eLpNorm_congr_ae (EventuallyEq.rfl.sub
          (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hf n)).2.coeFn_toLp.symm)
      rw [heq]
      have hd : Tendsto (fun n ↦ dist Du (Dun n)) atTop (𝓝 0) := by
        simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hDu
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
    exact ⟨u, Du, hconv_u, hconv_Du⟩
  -- Any two smooth approximating sequences to `A.indicator h` yield the same `Lp` limit.
  have hlim_unique : ∀ {h : Euclid3 → ℂ} {f₁ f₂ : ℕ → Euclid3 → ℂ}
      {u₁ u₂ : Lp Vec3C p μA} {Du₁ Du₂ : Lp Mat3C p μA},
      (∀ n, ContDiff ℝ ∞ (f₁ n)) → (∀ n, ContDiff ℝ ∞ (f₂ n)) →
      Tendsto (fun n ↦ eLpNorm (A.indicator h - f₁ n) p volume) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (A.indicator h - f₂ n) p volume) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((u₁ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₁ n)) p μA)
        atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((Du₁ : Euclid3 → Mat3C) -
        classicalGradVec3C (d.bogovskiiAnnCl (f₁ n))) p μA) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((u₂ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₂ n)) p μA)
        atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((Du₂ : Euclid3 → Mat3C) -
        classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA) atTop (𝓝 0) →
      u₁ = u₂ ∧ Du₁ = Du₂ := by
    intro h f₁ f₂ u₁ u₂ Du₁ Du₂ hf₁ hf₂ ht1 ht2 hu1 hDu1 hu2 hDu2
    have h12 : Tendsto (fun n ↦ eLpNorm (f₁ n - f₂ n) p volume) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ht1.add ht2) (fun _ ↦ bot_le) fun n ↦ ?_
      have heq : f₁ n - f₂ n = (f₁ n - A.indicator h) + (A.indicator h - f₂ n) := by
        ext x; simp
      rw [heq]
      exact (eLpNorm_add_le hp1).trans (by rw [eLpNorm_sub_comm])
    have hcl12_u : Tendsto (fun n ↦
        eLpNorm (d.bogovskiiAnnCl (f₁ n) - d.bogovskiiAnnCl (f₂ n)) p μA) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ENNReal.Tendsto.const_mul h12 (Or.inr ENNReal.ofReal_ne_top)))
        (fun _ ↦ bot_le) fun n ↦ le_self_add.trans (hW1_sub (hf₁ n) (hf₂ n))
    have hcl12_Du : Tendsto (fun n ↦
        eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (f₁ n)) -
          classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ENNReal.Tendsto.const_mul h12 (Or.inr ENNReal.ofReal_ne_top)))
        (fun _ ↦ bot_le) fun n ↦ le_add_self.trans (hW1_sub (hf₁ n) (hf₂ n))
    have hu_eq0 : edist u₁ u₂ = 0 := by
      have hle : ∀ n, edist u₁ u₂ ≤
          eLpNorm ((u₁ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₁ n)) p μA +
          eLpNorm (d.bogovskiiAnnCl (f₁ n) - d.bogovskiiAnnCl (f₂ n)) p μA +
          eLpNorm ((u₂ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₂ n)) p μA := fun n ↦ by
        rw [Lp.edist_def]
        have heq : (u₁ : Euclid3 → Vec3C) - (u₂ : Euclid3 → Vec3C) =
            ((u₁ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₁ n)) +
            (d.bogovskiiAnnCl (f₁ n) - d.bogovskiiAnnCl (f₂ n)) +
            (d.bogovskiiAnnCl (f₂ n) - (u₂ : Euclid3 → Vec3C)) := by ext x j; simp
        rw [heq]
        exact (eLpNorm_add_le hp1).trans
          (add_le_add (eLpNorm_add_le hp1) (by rw [eLpNorm_sub_comm]))
      have ht0 : Tendsto (fun n ↦
          eLpNorm ((u₁ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₁ n)) p μA +
          eLpNorm (d.bogovskiiAnnCl (f₁ n) - d.bogovskiiAnnCl (f₂ n)) p μA +
          eLpNorm ((u₂ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f₂ n)) p μA)
          atTop (𝓝 0) := by
        simpa using (hu1.add hcl12_u).add hu2
      exact le_antisymm (ge_of_tendsto ht0 (Eventually.of_forall hle)) bot_le
    have hDu_eq0 : edist Du₁ Du₂ = 0 := by
      have hle : ∀ n, edist Du₁ Du₂ ≤
          eLpNorm ((Du₁ : Euclid3 → Mat3C) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₁ n))) p μA +
          eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (f₁ n)) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA +
          eLpNorm ((Du₂ : Euclid3 → Mat3C) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA := fun n ↦ by
        rw [Lp.edist_def]
        have heq : (Du₁ : Euclid3 → Mat3C) - (Du₂ : Euclid3 → Mat3C) =
            ((Du₁ : Euclid3 → Mat3C) - classicalGradVec3C (d.bogovskiiAnnCl (f₁ n))) +
            (classicalGradVec3C (d.bogovskiiAnnCl (f₁ n)) -
              classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) +
            (classicalGradVec3C (d.bogovskiiAnnCl (f₂ n)) - (Du₂ : Euclid3 → Mat3C)) := by
          ext x ij; simp
        rw [heq]
        exact (eLpNorm_add_le hp1).trans
          (add_le_add (eLpNorm_add_le hp1) (by rw [eLpNorm_sub_comm]))
      have ht0 : Tendsto (fun n ↦
          eLpNorm ((Du₁ : Euclid3 → Mat3C) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₁ n))) p μA +
          eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (f₁ n)) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA +
          eLpNorm ((Du₂ : Euclid3 → Mat3C) -
            classicalGradVec3C (d.bogovskiiAnnCl (f₂ n))) p μA) atTop (𝓝 0) := by
        simpa using (hDu1.add hcl12_Du).add hDu2
      exact le_antisymm (ge_of_tendsto ht0 (Eventually.of_forall hle)) bot_le
    exact ⟨edist_eq_zero.mp hu_eq0, edist_eq_zero.mp hDu_eq0⟩
  -- Define the `ℂ`-submodules `S_lq` (zero-mean $L^q(A)$) and `S_sm` ($C_{c,0}^\infty(A)$).
  let S_lq : Submodule ℂ (Euclid3 → ℂ) :=
    { carrier := {h | IsZeroMeanOn A h ∧ MemLp h p μA}
      zero_mem' := ⟨isZeroMeanOn_zero A, MemLp.zero⟩
      add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦
        ⟨by
          rw [isZeroMeanOn_iff]
          exact ⟨hh₁.1.1.add hh₂.1.1, by rw [Pi.add_def, integral_add hh₁.1.1 hh₂.1.1,
            hh₁.1.2, hh₂.1.2, add_zero]⟩,
        hh₁.2.add hh₂.2⟩
      smul_mem' := fun c {h} hh ↦
        ⟨by
          rw [isZeroMeanOn_iff]
          exact ⟨hh.1.1.smul c, by rw [Pi.smul_def, integral_smul, hh.1.2, smul_zero]⟩,
        hh.2.const_smul c⟩ }
  let S_sm : Submodule ℂ (Euclid3 → ℂ) :=
    { carrier := {h | IsSmoothCompactComplexTestOn A h ∧ IsZeroMeanOn A h}
      zero_mem' := ⟨⟨⟨HasCompactSupport.zero, contDiff_const, by simp⟩,
        ⟨HasCompactSupport.zero, contDiff_const, by simp⟩⟩, isZeroMeanOn_zero A⟩
      add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
        have hcd := (contDiff_of_isSmoothCompactComplexTestOn hh₁.1).add
          (contDiff_of_isSmoothCompactComplexTestOn hh₂.1)
        have hsub : tsupport (h₁ + h₂) ⊆ A := (tsupport_add (f := h₁) (g := h₂)).trans
          (union_subset (tsupport_subset_of_isSmoothCompactComplexTestOn hh₁.1)
            (tsupport_subset_of_isSmoothCompactComplexTestOn hh₂.1))
        have hcs : HasCompactSupport (h₁ + h₂) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
            ((subset_tsupport _).trans (hsub.trans
              ((sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall)))
        refine ⟨isSmoothCompactComplexTestOn_of_contDiff_tsupport hcs hcd hsub, ?_⟩
        rw [isZeroMeanOn_iff]
        exact ⟨hh₁.2.1.add hh₂.2.1, by rw [Pi.add_def, integral_add hh₁.2.1 hh₂.2.1,
          hh₁.2.2, hh₂.2.2, add_zero]⟩
      smul_mem' := fun c {h} hh ↦ by
        have hcd := (contDiff_of_isSmoothCompactComplexTestOn hh.1).const_smul c
        have hsub : tsupport (c • h) ⊆ A :=
          (tsupport_smul_subset_right (f := fun _ ↦ c) h).trans
            (tsupport_subset_of_isSmoothCompactComplexTestOn hh.1)
        have hcs : HasCompactSupport (c • h) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
            ((subset_tsupport _).trans (hsub.trans
              ((sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall)))
        refine ⟨isSmoothCompactComplexTestOn_of_contDiff_tsupport hcs hcd hsub, ?_⟩
        rw [isZeroMeanOn_iff]
        exact ⟨hh.2.1.smul c, by rw [Pi.smul_def, integral_smul, hh.2.2, smul_zero]⟩ }
  -- Extract the canonical `Lp` extension `(T₀ h, DT₀ h)` on `S_lq`.
  have hT_ex : ∀ h : S_lq, ∃ (u : Lp Vec3C p μA) (Du : Lp Mat3C p μA),
      ∀ f : ℕ → Euclid3 → ℂ, (∀ n, ContDiff ℝ ∞ (f n)) →
        Tendsto (fun n ↦ eLpNorm (A.indicator h.val - f n) p volume) atTop (𝓝 0) →
        Tendsto (fun n ↦ eLpNorm ((u : Euclid3 → Vec3C) - d.bogovskiiAnnCl (f n)) p μA)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((Du : Euclid3 → Mat3C) -
          classicalGradVec3C (d.bogovskiiAnnCl (f n))) p μA) atTop (𝓝 0) := by
    intro h
    obtain ⟨g, hg_test, _, hg_tend⟩ :=
      exists_seq_smooth_zeroMean_tendsto hA_open hA_fin hbump_supp hbump_int hq h.property.1
          h.property.2
    have hg_cd : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
      contDiff_of_isSmoothCompactComplexTestOn (hg_test n)
    obtain ⟨u, Du, hu, hDu⟩ := hexists_lim hg_cd hg_tend
    refine ⟨u, Du, fun f hf hftend ↦ ?_⟩
    obtain ⟨u', Du', hu', hDu'⟩ := hexists_lim hf hftend
    obtain ⟨rfl, rfl⟩ := hlim_unique hg_cd hf hg_tend hftend hu hDu hu' hDu'
    exact ⟨hu', hDu'⟩
  choose T₀ DT₀ hT_approx using hT_ex
  have hT₀_linear : ∀ (c₁ c₂ : ℂ) (h₁ h₂ : S_lq),
      T₀ (c₁ • h₁ + c₂ • h₂) = c₁ • T₀ h₁ + c₂ • T₀ h₂ := by
    intro c₁ c₂ h₁ h₂
    obtain ⟨g₁, hg1t, _, hg1⟩ :=
      exists_seq_smooth_zeroMean_tendsto hA_open hA_fin hbump_supp hbump_int hq h₁.property.1
          h₁.property.2
    obtain ⟨g₂, hg2t, _, hg2⟩ :=
      exists_seq_smooth_zeroMean_tendsto hA_open hA_fin hbump_supp hbump_int hq h₂.property.1
          h₂.property.2
    have hcd1 : ∀ n, ContDiff ℝ ∞ (g₁ n) := fun n ↦
      contDiff_of_isSmoothCompactComplexTestOn (hg1t n)
    have hcd2 : ∀ n, ContDiff ℝ ∞ (g₂ n) := fun n ↦
      contDiff_of_isSmoothCompactComplexTestOn (hg2t n)
    let g : ℕ → Euclid3 → ℂ := fun n ↦ c₁ • g₁ n + c₂ • g₂ n
    have hg_cd : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
      ((hcd1 n).const_smul c₁).add ((hcd2 n).const_smul c₂)
    have hg_tend : Tendsto (fun n ↦
        eLpNorm (A.indicator (c₁ • h₁ + c₂ • h₂).val - g n) p volume) atTop (𝓝 0) := by
      have ht_rhs : Tendsto (fun n ↦
          ‖c₁‖ₑ * eLpNorm (A.indicator h₁.val - g₁ n) p volume +
          ‖c₂‖ₑ * eLpNorm (A.indicator h₂.val - g₂ n) p volume) atTop (𝓝 0) := by
        simpa using (ENNReal.Tendsto.const_mul hg1 (Or.inr eNorm_ne_top)).add
          (ENNReal.Tendsto.const_mul hg2 (Or.inr eNorm_ne_top))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
        (fun _ ↦ bot_le) fun n ↦ ?_
      have heq : A.indicator (c₁ • h₁ + c₂ • h₂).val - g n =
          c₁ • (A.indicator h₁.val - g₁ n) + c₂ • (A.indicator h₂.val - g₂ n) := by
        ext x
        by_cases hx : x ∈ A <;> (simp [g, hx, smul_eq_mul]; ring)
      rw [heq]
      exact (eLpNorm_add_le hp1).trans (by rw [eLpNorm_const_smul, eLpNorm_const_smul])
    have h1 := (hT_approx h₁ g₁ hcd1 hg1).1
    have h2 := (hT_approx h₂ g₂ hcd2 hg2).1
    have hcomb : Tendsto (fun n ↦
        eLpNorm (((c₁ • T₀ h₁ + c₂ • T₀ h₂ : Lp Vec3C p μA) : Euclid3 → Vec3C) -
          d.bogovskiiAnnCl (g n)) p μA) atTop (𝓝 0) := by
      have ht_rhs : Tendsto (fun n ↦
          ‖c₁‖ₑ * eLpNorm ((T₀ h₁ : Euclid3 → Vec3C) -
            d.bogovskiiAnnCl (g₁ n)) p μA +
          ‖c₂‖ₑ * eLpNorm ((T₀ h₂ : Euclid3 → Vec3C) -
            d.bogovskiiAnnCl (g₂ n)) p μA) atTop (𝓝 0) := by
        simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr eNorm_ne_top)).add
          (ENNReal.Tendsto.const_mul h2 (Or.inr eNorm_ne_top))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hae : ((c₁ • T₀ h₁ + c₂ • T₀ h₂ : Lp Vec3C p μA) : Euclid3 → Vec3C) -
            d.bogovskiiAnnCl (g n) =ᵐ[μA]
          c₁ • ((T₀ h₁ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g₁ n)) +
          c₂ • ((T₀ h₂ : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g₂ n)) := by
        filter_upwards [Lp.coeFn_add (c₁ • T₀ h₁) (c₂ • T₀ h₂),
          Lp.coeFn_smul c₁ (T₀ h₁), Lp.coeFn_smul c₂ (T₀ h₂)] with x hadd hs1 hs2
        have hlin_n := congrFun (d.bogovskiiAnnCl_linear c₁ c₂ (hcd1 n).continuous
          (hcd2 n).continuous) x
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hadd, hs1, hs2, g] at hlin_n ⊢
        rw [hlin_n]
        ext j; simp [smul_eq_mul]; ring
      rw [eLpNorm_congr_ae hae]
      exact (eLpNorm_add_le hp1).trans (by rw [eLpNorm_const_smul, eLpNorm_const_smul])
    have hmain := hT_approx (c₁ • h₁ + c₂ • h₂) g hg_cd hg_tend
    exact (hlim_unique hg_cd hg_cd hg_tend hg_tend hmain.1 hmain.2 hcomb hmain.2).1
  have hT₀_sm : ∀ h : S_lq, h.val ∈ S_sm →
      (T₀ h : Euclid3 → Vec3C) =ᵐ[μA] d.bogovskiiAnnCl h.val := by
    intro h hh_sm
    have hcd := contDiff_of_isSmoothCompactComplexTestOn hh_sm.1
    have hsupp := tsupport_subset_of_isSmoothCompactComplexTestOn hh_sm.1
    have hind : A.indicator h.val = h.val := by
      ext x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)).symm
    have ht0 : Tendsto (fun _ : ℕ ↦ eLpNorm (A.indicator h.val - h.val) p volume)
        atTop (𝓝 0) := by
      simp [hind]
    have hconv := (hT_approx h (fun _ ↦ h.val) (fun _ ↦ hcd) ht0).1
    have h0 : eLpNorm ((T₀ h : Euclid3 → Vec3C) - d.bogovskiiAnnCl h.val) p μA = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconv
    have hsub0 : (T₀ h : Euclid3 → Vec3C) - d.bogovskiiAnnCl h.val =ᵐ[μA] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp h0
    filter_upwards [hsub0] with x hx
    exact sub_eq_zero.mp hx
  -- Build strictly `ℂ`-linear pointwise representative `B` via complementary subspace and basis.
  let M_sm : Submodule ℂ S_lq := S_sm.comap S_lq.subtype
  obtain ⟨M_comp, hcompl⟩ := Submodule.exists_isCompl M_sm
  let eSplit : S_lq ≃ₗ[ℂ] M_sm × M_comp :=
    (Submodule.prodEquivOfIsCompl M_sm M_comp hcompl).symm
  let L_sm : M_sm →ₗ[ℂ] (Euclid3 → Vec3C) :=
    { toFun := fun v ↦ d.bogovskiiAnnCl v.val.val
      map_add' := fun v₁ v₂ ↦ by
        have h1 := (contDiff_of_isSmoothCompactComplexTestOn v₁.property.1).continuous
        have h2 := (contDiff_of_isSmoothCompactComplexTestOn v₂.property.1).continuous
        simpa using d.bogovskiiAnnCl_linear 1 1 h1 h2
      map_smul' := fun c v ↦ by
        have hv := (contDiff_of_isSmoothCompactComplexTestOn v.property.1).continuous
        simpa using d.bogovskiiAnnCl_linear c 0 hv
          (continuous_zero : Continuous (0 : Euclid3 → ℂ)) }
  let b := Module.Basis.ofVectorSpace ℂ M_comp
  let L_comp : M_comp →ₗ[ℂ] (Euclid3 → Vec3C) :=
    b.constr ℂ fun i ↦ A.indicator (T₀ (b i).val : Euclid3 → Vec3C)
  let L_tot : S_lq →ₗ[ℂ] (Euclid3 → Vec3C) :=
    { toFun := fun v ↦ L_sm (eSplit v).1 + L_comp (eSplit v).2
      map_add' := fun v₁ v₂ ↦ by simp [map_add]; abel
      map_smul' := fun c v ↦ by simp [map_smul] }
  have hL_comp_props : ∀ w : M_comp,
      (∀ x ∉ A, L_comp w x = 0) ∧ L_comp w =ᵐ[μA] (T₀ w.val : Euclid3 → Vec3C) := by
    intro w
    have hlin_comb : w = (b.repr w).sum fun i c ↦ c • b i := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    have hL_eq : L_comp w = (b.repr w).sum fun i c ↦
        c • A.indicator (T₀ (b i).val : Euclid3 → Vec3C) := by
      change (b.constr ℂ fun i ↦ A.indicator (T₀ (b i).val : Euclid3 → Vec3C)) w = _
      rw [Module.Basis.constr_apply]
    constructor
    · intro x hx
      rw [hL_eq, Finsupp.sum]
      simp only [Finset.sum_apply, Pi.smul_apply, indicator_of_notMem hx, smul_zero,
        Finset.sum_const_zero]
    · have hsum_ind : ∀ s : Finset (Module.Basis.ofVectorSpaceIndex ℂ M_comp),
          (∑ i ∈ s, b.repr w i • A.indicator (T₀ (b i).val : Euclid3 → Vec3C)) =ᵐ[μA]
            (T₀ (∑ i ∈ s, b.repr w i • (b i).val) : Euclid3 → Vec3C) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : T₀ (0 : S_lq) = 0 := by
            have := hT₀_linear 0 0 0 0; simpa using this
          rw [h0]
          exact Lp.coeFn_zero Vec3C p μA |>.symm
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          have hT_step : T₀ (b.repr w a • (b a).val + ∑ i ∈ s, b.repr w i • (b i).val) =
              b.repr w a • T₀ (b a).val + T₀ (∑ i ∈ s, b.repr w i • (b i).val) := by
            simpa using hT₀_linear (b.repr w a) 1 (b a).val (∑ i ∈ s, b.repr w i • (b i).val)
          rw [hT_step]
          filter_upwards [ae_restrict_mem hA_meas, ih,
            Lp.coeFn_add (b.repr w a • T₀ (b a).val) (T₀ (∑ i ∈ s, b.repr w i • (b i).val)),
            Lp.coeFn_smul (b.repr w a) (T₀ (b a).val)] with x hx hih hadd hsm
          simp only [Pi.add_apply, Pi.smul_apply, indicator_of_mem hx, hadd, hsm, hih]
      have hw_coe : w.val = ∑ i ∈ (b.repr w).support, b.repr w i • (b i).val := by
        have := congrArg Subtype.val hlin_comb
        simpa [Finsupp.sum] using this
      rw [hL_eq, Finsupp.sum, hw_coe]
      exact hsum_ind (b.repr w).support
  have hL_tot_zero : ∀ v : S_lq, ∀ x ∉ A, L_tot v x = 0 := fun v x hx ↦ by
    dsimp only [L_tot, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply]
    have h1 : L_sm (eSplit v).1 x = 0 := by
      have htest := d.isSmoothCompactVec3TestOn_bogovskiiAnnCl
        (eSplit v).1.property.1.1 (eSplit v).1.property.1.2
      ext j
      exact Complex.ext
        (image_eq_zero_of_notMem_tsupport
          (f := fun y ↦ (d.bogovskiiAnnCl (eSplit v).1.val.val y j).re)
          fun hm ↦ hx ((htest j).1.2.2 hm))
        (image_eq_zero_of_notMem_tsupport
          (f := fun y ↦ (d.bogovskiiAnnCl (eSplit v).1.val.val y j).im)
          fun hm ↦ hx ((htest j).2.2.2 hm))
    have h2 : L_comp (eSplit v).2 x = 0 := (hL_comp_props (eSplit v).2).1 x hx
    simp [h1, h2]
  have hL_tot_ae : ∀ v : S_lq, L_tot v =ᵐ[μA] (T₀ v : Euclid3 → Vec3C) := fun v ↦ by
    have hv_eq : (eSplit v).1.val + (eSplit v).2.val = v := by
      have := (Submodule.prodEquivOfIsCompl M_sm M_comp hcompl).apply_symm_apply v
      simpa [eSplit, Submodule.coe_prodEquivOfIsCompl'] using this
    have hT_add : T₀ v = T₀ (eSplit v).1.val + T₀ (eSplit v).2.val := by
      conv_lhs => rw [← hv_eq]
      simpa using hT₀_linear 1 1 (eSplit v).1.val (eSplit v).2.val
    have h1 : L_sm (eSplit v).1 =ᵐ[μA] (T₀ (eSplit v).1.val : Euclid3 → Vec3C) :=
      (hT₀_sm (eSplit v).1.val (eSplit v).1.property).symm
    have h2 : L_comp (eSplit v).2 =ᵐ[μA] (T₀ (eSplit v).2.val : Euclid3 → Vec3C) :=
      (hL_comp_props (eSplit v).2).2
    rw [hT_add]
    filter_upwards [h1, h2, Lp.coeFn_add (T₀ (eSplit v).1.val) (T₀ (eSplit v).2.val)]
      with x hx1 hx2 hadd
    dsimp only [L_tot, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, hx1, hx2, hadd]
  let B : (Euclid3 → ℂ) → Euclid3 → Vec3C := fun h ↦ by
    classical exact if hh : h ∈ S_lq then L_tot ⟨h, hh⟩ else 0
  have hB_mem : ∀ {h : Euclid3 → ℂ} (hh : h ∈ S_lq), B h = L_tot ⟨h, hh⟩ :=
    fun hh ↦ by simp [B, hh]
  refine ⟨C₁, B, hC₁_pos, ?_, ?_, ?_, ?_⟩
  · -- 1. Strict `ℂ`-linearity on `S_lq`.
    intro c₁ c₂ h₁ h₂ hm₁ hm₂ hl₁ hl₂
    have hh₁ : h₁ ∈ S_lq := ⟨hm₁, hl₁⟩
    have hh₂ : h₂ ∈ S_lq := ⟨hm₂, hl₂⟩
    have hh12 : c₁ • h₁ + c₂ • h₂ ∈ S_lq :=
      S_lq.add_mem (S_lq.smul_mem c₁ hh₁) (S_lq.smul_mem c₂ hh₂)
    rw [hB_mem hh12, hB_mem hh₁, hB_mem hh₂]
    have hsub : (⟨c₁ • h₁ + c₂ • h₂, hh12⟩ : S_lq) =
        c₁ • ⟨h₁, hh₁⟩ + c₂ • ⟨h₂, hh₂⟩ := rfl
    rw [hsub, map_add, map_smul, map_smul]
  · -- 2. Support, zero trace, divergence, `MemLp`, $W^{1,q}$ bound, smooth identification.
    intro h hmean hh
    have hhS : h ∈ S_lq := ⟨hmean, hh⟩
    let v : S_lq := ⟨h, hhS⟩
    have hBv : B h = L_tot v := hB_mem hhS
    have hB_ae : B h =ᵐ[μA] (T₀ v : Euclid3 → Vec3C) := hBv ▸ hL_tot_ae v
    have hBu_mem : MemLp (B h) p μA := (Lp.memLp (T₀ v)).ae_eq hB_ae.symm
    have hDB_mem : MemLp (DT₀ v : Euclid3 → Mat3C) p μA := Lp.memLp (DT₀ v)
    obtain ⟨g, hg_test, hg_mean, hg_tend⟩ :=
      exists_seq_smooth_zeroMean_tendsto hA_open hA_fin hbump_supp hbump_int hq hmean hh
    have hg_cd : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
      contDiff_of_isSmoothCompactComplexTestOn (hg_test n)
    have happrox_g := hT_approx v g hg_cd hg_tend
    have htu_B : Tendsto (fun n ↦ eLpNorm (B h - d.bogovskiiAnnCl (g n)) p μA)
        atTop (𝓝 0) :=
      happrox_g.1.congr fun n ↦ eLpNorm_congr_ae (hB_ae.symm.sub EventuallyEq.rfl)
    have hgn_tend_A : Tendsto (fun n ↦ eLpNorm (h - g n) p μA) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hae : h - g n =ᵐ[μA] A.indicator h - g n := by
        filter_upwards [ae_restrict_mem hA_meas] with x hx
        simp [indicator_of_mem hx]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    refine ⟨fun x hx ↦ hBv ▸ hL_tot_zero v x hx, (DT₀ v : Euclid3 → Mat3C),
      hasZeroDirichletTraceOn_of_smooth_approx hq hBu_mem hDB_mem
        (fun n ↦ d.isSmoothCompactVec3TestOn_bogovskiiAnnCl (hg_test n).1 (hg_test n).2)
        htu_B happrox_g.2,
      divOfGrad_ae_eq_of_smooth_approx hq hDB_mem
        (fun n ↦ (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hg_cd n)).2)
        (fun n ↦ ae_of_all _ fun x ↦ d.divOfGrad_classicalGrad_bogovskiiAnnCl (hg_cd n)
          (tsupport_subset_of_isSmoothCompactComplexTestOn (hg_test n)) (hg_mean n) x)
        hgn_tend_A happrox_g.2,
      hBu_mem, hDB_mem, ?_, ?_⟩
    · -- $W^{1,q}(A)$ norm bound.
      have hle_eLp : eLpNorm (B h) p μA + eLpNorm (DT₀ v : Euclid3 → Mat3C) p μA ≤
          ENNReal.ofReal C₁ * eLpNorm h p μA := by
        rw [eLpNorm_congr_ae hB_ae]
        have hstep : ∀ n, eLpNorm (T₀ v : Euclid3 → Vec3C) p μA +
              eLpNorm (DT₀ v : Euclid3 → Mat3C) p μA ≤
            eLpNorm ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) p μA +
            eLpNorm ((DT₀ v : Euclid3 → Mat3C) -
              classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA +
            ENNReal.ofReal C₁ * (eLpNorm (A.indicator h - g n) p volume + eLpNorm h p μA) := by
          intro n
          have h1 : eLpNorm (T₀ v : Euclid3 → Vec3C) p μA ≤
              eLpNorm ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) p μA +
                eLpNorm (d.bogovskiiAnnCl (g n)) p μA := by
            have heq : (T₀ v : Euclid3 → Vec3C) =
                ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) +
                  d.bogovskiiAnnCl (g n) := by ext x j; simp
            conv_lhs => rw [heq]
            exact eLpNorm_add_le hp1
          have h2 : eLpNorm (DT₀ v : Euclid3 → Mat3C) p μA ≤
              eLpNorm ((DT₀ v : Euclid3 → Mat3C) -
                classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA +
              eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA := by
            have heq : (DT₀ v : Euclid3 → Mat3C) =
                ((DT₀ v : Euclid3 → Mat3C) - classicalGradVec3C (d.bogovskiiAnnCl (g n))) +
                  classicalGradVec3C (d.bogovskiiAnnCl (g n)) := by ext x ij; simp
            conv_lhs => rw [heq]
            exact eLpNorm_add_le hp1
          have hgn : eLpNorm (g n) p volume ≤
              eLpNorm (A.indicator h - g n) p volume + eLpNorm h p μA := by
            have heq : g n = (g n - A.indicator h) + A.indicator h := by ext x; simp
            conv_lhs => rw [heq]
            exact (eLpNorm_add_le hp1).trans (by
              rw [eLpNorm_sub_comm,
                eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet])
          have hcln : eLpNorm (d.bogovskiiAnnCl (g n)) p μA +
              eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA ≤
              ENNReal.ofReal C₁ * (eLpNorm (A.indicator h - g n) p volume + eLpNorm h p μA) :=
            (hW1_sum (hg_cd n)).trans (by gcongr)
          calc eLpNorm (T₀ v : Euclid3 → Vec3C) p μA +
                  eLpNorm (DT₀ v : Euclid3 → Mat3C) p μA
              ≤ (eLpNorm ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) p μA +
                  eLpNorm (d.bogovskiiAnnCl (g n)) p μA) +
                (eLpNorm ((DT₀ v : Euclid3 → Mat3C) -
                  classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA +
                  eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA) := add_le_add h1 h2
            _ = eLpNorm ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) p μA +
                eLpNorm ((DT₀ v : Euclid3 → Mat3C) -
                  classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA +
                (eLpNorm (d.bogovskiiAnnCl (g n)) p μA +
                  eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA) := by ring
            _ ≤ _ := add_le_add le_rfl hcln
        have htlim : Tendsto (fun n ↦
            eLpNorm ((T₀ v : Euclid3 → Vec3C) - d.bogovskiiAnnCl (g n)) p μA +
            eLpNorm ((DT₀ v : Euclid3 → Mat3C) -
              classicalGradVec3C (d.bogovskiiAnnCl (g n))) p μA +
            ENNReal.ofReal C₁ * (eLpNorm (A.indicator h - g n) p volume + eLpNorm h p μA))
            atTop (𝓝 (ENNReal.ofReal C₁ * eLpNorm h p μA)) := by
          have h1 := (happrox_g.1.add happrox_g.2).add
            (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C₁)
              (hg_tend.add (tendsto_const_nhds (x := eLpNorm h p μA)))
              (Or.inr ENNReal.ofReal_ne_top))
          simpa using h1
        exact ge_of_tendsto htlim (Eventually.of_forall hstep)
      have hfin_u : eLpNorm (B h) p μA ≠ ⊤ := hBu_mem.eLpNorm_lt_top.ne
      have hfin_Du : eLpNorm (DT₀ v : Euclid3 → Mat3C) p μA ≠ ⊤ :=
        hDB_mem.eLpNorm_lt_top.ne
      have hfin_h : eLpNorm h p μA ≠ ⊤ := hh.eLpNorm_lt_top.ne
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
        ← ENNReal.toReal_add hfin_u hfin_Du]
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_h) hle_eLp
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_pos.le] using h
    · -- General smooth-approximation identification.
      intro f hf hftend
      have hpair := hT_approx v f hf hftend
      exact ⟨hpair.1.congr fun n ↦
          eLpNorm_congr_ae (hB_ae.symm.sub EventuallyEq.rfl), hpair.2⟩
  · -- 3. Exact agreement with `d.bogovskiiAnnCl` and $C_c^\infty(A)$ preservation on `S_sm`.
    intro h hhre hhim hmean
    have hh_test : IsSmoothCompactComplexTestOn A h := ⟨hhre, hhim⟩
    have hh_cd := contDiff_of_isSmoothCompactComplexTestOn hh_test
    have hh_supp := tsupport_subset_of_isSmoothCompactComplexTestOn hh_test
    have hh_cs : HasCompactSupport h :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
        ((subset_tsupport _).trans (hh_supp.trans
          ((sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall)))
    have hh_lp : MemLp h p μA := (hh_cd.continuous.memLp_of_hasCompactSupport hh_cs).restrict _
    have hhS : h ∈ S_lq := ⟨hmean, hh_lp⟩
    have hhM : (⟨h, hhS⟩ : S_lq) ∈ M_sm := ⟨hh_test, hmean⟩
    have heq : B h = d.bogovskiiAnnCl h := by
      rw [hB_mem hhS]
      dsimp only [L_tot, LinearMap.coe_mk, AddHom.coe_mk, eSplit]
      have hsp : (Submodule.prodEquivOfIsCompl M_sm M_comp hcompl).symm ⟨h, hhS⟩ =
          (⟨⟨h, hhS⟩, hhM⟩, 0) :=
        (Submodule.prodEquivOfIsCompl M_sm M_comp hcompl).symm_apply_eq.2 (by simp)
      rw [hsp, map_zero, add_zero]
      rfl
    exact ⟨heq, heq ▸ d.isSmoothCompactVec3TestOn_bogovskiiAnnCl hhre hhim⟩
  · -- 4. Exact adjoint pairing for all `h ∈ S_lq` and `ContDiff ℝ ∞ Ψ`.
    intro h Ψ hmean hh hΨ
    have hhS : h ∈ S_lq := ⟨hmean, hh⟩
    let v : S_lq := ⟨h, hhS⟩
    have hB_ae : B h =ᵐ[μA] (T₀ v : Euclid3 → Vec3C) := (hB_mem hhS) ▸ hL_tot_ae v
    have hBu_mem : MemLp (B h) p μA := (Lp.memLp (T₀ v)).ae_eq hB_ae.symm
    obtain ⟨g, hg_test, _, hg_tend⟩ :=
      exists_seq_smooth_zeroMean_tendsto hA_open hA_fin hbump_supp hbump_int hq hmean hh
    have hg_cd : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
      contDiff_of_isSmoothCompactComplexTestOn (hg_test n)
    have htu_B : Tendsto (fun n ↦ eLpNorm (B h - d.bogovskiiAnnCl (g n)) p μA)
        atTop (𝓝 0) :=
      (hT_approx v g hg_cd hg_tend).1.congr fun n ↦
        eLpNorm_congr_ae (hB_ae.symm.sub EventuallyEq.rfl)
    have hΨ_mem : MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μA :=
      memLp_restrict_of_continuous_of_isBounded hA_bdd hΨ.continuous _
    have hadjΨ_mem : MemLp (d.bogovskiiAnnAdj Ψ) (ENNReal.ofReal (q / (q - 1))) μA :=
      memLp_restrict_of_continuous_of_isBounded hA_bdd (d.contDiff_bogovskiiAnnAdj hΨ).continuous _
    have hgn_mem : ∀ n, MemLp (g n) p μA := fun n ↦
      memLp_restrict_of_continuous_of_isBounded hA_bdd (hg_cd n).continuous _
    have hun_mem : ∀ n, MemLp (d.bogovskiiAnnCl (g n)) p μA := fun n ↦
      (d.memLp_bogovskiiAnnCl_and_grad (q := q) (hg_cd n)).1
    have hpair : ∀ n, ∫ x in A, ∑ j : Fin 3, d.bogovskiiAnnCl (g n) x j * Ψ x j =
        ∫ y in A, g n y * d.bogovskiiAnnAdj Ψ y := fun n ↦ by
      have htest := d.isSmoothCompactVec3TestOn_bogovskiiAnnCl (hg_test n).1 (hg_test n).2
      have hsupp := tsupport_subset_of_isSmoothCompactComplexTestOn (hg_test n)
      have hL : ∫ x in A, ∑ j : Fin 3, d.bogovskiiAnnCl (g n) x j * Ψ x j =
          ∫ x : Euclid3, ∑ j : Fin 3, d.bogovskiiAnnCl (g n) x j * Ψ x j := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : d.bogovskiiAnnCl (g n) x j = 0 := Complex.ext
          (image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ (d.bogovskiiAnnCl (g n) y j).re) fun hm ↦ hx ((htest j).1.2.2 hm))
          (image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ (d.bogovskiiAnnCl (g n) y j).im) fun hm ↦ hx ((htest j).2.2.2 hm))
        simp [h0]
      have hR : ∫ y in A, g n y * d.bogovskiiAnnAdj Ψ y =
          ∫ y : Euclid3, g n y * d.bogovskiiAnnAdj Ψ y := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
        have h0 : g n y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hsupp hm)
        simp [h0]
      rw [hL, hR]
      exact d.integral_bogovskiiAnnCl_eq_adjoint (hg_cd n) hΨ
    have hgn_tend_A : Tendsto (fun n ↦ eLpNorm (h - g n) p μA) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hae : h - g n =ᵐ[μA] A.indicator h - g n := by
        filter_upwards [ae_restrict_mem hA_meas] with x hx
        simp [indicator_of_mem hx]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact integral_eq_adjoint_of_smooth_approx hq hh hBu_mem hΨ_mem hadjΨ_mem hgn_mem hun_mem
      hpair hgn_tend_A htu_B

end AnnularStarCover

end TauCeti.PDE
