module

public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant

/-!
# Yudin–Babenko Upper Bound for Spherical Polytorus Lebesgue Constants

This module bridges Haar probability integration on the polytorus $\mathbb{T}^n$ with Lebesgue
integration on the centered unit cube $[-1/2, 1/2]^n$ and establishes Yudin's dyadic-shell
Parseval upper bound for the $L^1(\mathbb{T}^n)$ norm of the spherical Dirichlet kernel:
$$\int_{\mathbb{T}^n} \Bigl|\sum_{\substack{\alpha \in \mathbb{Z}^n \\ \|\alpha\|_2 \le m}}
    z^\alpha\Bigr| \, d\mu_{\mathbb{T}^n}(z) \le
  \bigl(1 + 4\sqrt{n}\,3^{(n - 1) / 2}\bigr) m^{(n - 1) / 2}$$
for all dimensions $n \ge 2$ and integers $m \ge 1$, proved unconditionally under standard Lean
axioms.

## Main results

- `PaperLib.Fourier.integral_haarProb_torus_eq_setIntegral_cube`: Haar probability
  integral on $\mathbb{T}^n$ equals the Lebesgue integral over $[-1/2, 1/2]^n$ via
  $x \mapsto (e^{2\pi i x_j})_j$.
- `PaperLib.Fourier.sq_setIntegral_le_volume_mul_setIntegral_sq`: Cauchy–Schwarz
  inequality $(\int_s f)^2 \le \mu(s) \int_s f^2$ on a finite-measure set.
- `PaperLib.Fourier.integral_norm_sphericalDirichlet_le`: dyadic-shell Parseval
  upper bound of order $m^{(n - 1) / 2}$ for spherical Dirichlet kernels ($n \ge 2$, $m \ge 1$).

## References

- K. I. Babenko, *On summability and convergence of eigenfunction expansions of a differential
  operator*, Mat. Sb. (N.S.) **91(133)** (1973), 147–201; English transl., Math. USSR-Sb. **20**
  (1973), no. 2, 157–211. DOI: `10.1070/sm1973v020n02abeh001868`.
- V. A. Yudin, *Behavior of Lebesgue constants*, Mat. Zametki **17** (1975), no. 3, 401–405;
  English transl., Math. Notes **17** (1975), 233–235. DOI: `10.1007/bf01099016`.
- R. M. Trigub and E. S. Belinsky, *Fourier Analysis and Approximation of Functions*, Kluwer /
  Springer, 2004, Theorem 4.1.5. DOI: `10.1007/978-1-4020-2876-2`, ISBN: `9789048166411`.

## Tags

spherical Dirichlet kernel, Lebesgue constant, polytorus, dyadic shell, Parseval
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Real

namespace PaperLib.Fourier

/-! ### 1. Torus Haar Integral as a Unit-Cube Lebesgue Integral -/

private abbrev unitCubePi (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

private abbrev unitCubeIoc (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)

private def circleExpTwoPi (x : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * x)

private lemma continuous_circleExpTwoPi : Continuous circleExpTwoPi :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private lemma measurePreserving_circleExpTwoPi :
    MeasurePreserving circleExpTwoPi (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
      (TauCeti.haarProb Circle) := by
  refine ⟨continuous_circleExpTwoPi.measurable, ?_⟩
  have h1 : (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map circleExpTwoPi univ = 1 := by
    rw [Measure.map_apply continuous_circleExpTwoPi.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    norm_num
  have : IsProbabilityMeasure
      ((volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map circleExpTwoPi) := ⟨h1⟩
  refine Measure.ext fun s hs ↦ ?_
  have hreal :
      ((volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map circleExpTwoPi).real s =
        (TauCeti.haarProb Circle).real s := by
    have hha := Circle.integral_haarProb_eq_neg_pi_pi (s.indicator fun _ ↦ (1 : ℝ))
    have hlhs : ∫ z : Circle, s.indicator (fun _ ↦ (1 : ℝ)) z ∂TauCeti.haarProb Circle =
        (TauCeti.haarProb Circle).real s := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    have hrhs : (2 * Real.pi)⁻¹ •
        ∫ θ in (-Real.pi)..Real.pi, s.indicator (fun _ ↦ (1 : ℝ)) (Circle.exp θ) =
        ((volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map circleExpTwoPi).real s := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun θ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (Circle.exp θ))
        (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) Real.two_pi_pos.ne'
      have ha : 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi := by ring
      have hb : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [ha, hb] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      have hind : (fun x : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (Circle.exp (2 * Real.pi * x))) =
          (circleExpTwoPi ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        rfl
      rw [hind, integral_indicator (hs.preimage continuous_circleExpTwoPi.measurable),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.real,
        Measure.map_apply continuous_circleExpTwoPi.measurable hs]
    rw [← hrhs, ← hha, hlhs]
  have hfin1 : ((volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).map circleExpTwoPi) s ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : (TauCeti.haarProb Circle) s ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
  exact congrArg ENNReal.ofReal hreal

private lemma measurePreserving_torusExpTwoPi (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → ℝ) j ↦ circleExpTwoPi (x j))
      (volume.restrict (unitCubeIoc n)) (TauCeti.haarProb (Fin n → Circle)) := by
  have hcont : Continuous (fun (x : Fin n → ℝ) j ↦ circleExpTwoPi (x j)) :=
    continuous_pi fun j ↦ continuous_circleExpTwoPi.comp (continuous_apply j)
  have hmeas : Measurable (fun (x : Fin n → ℝ) j ↦ circleExpTwoPi (x j)) := hcont.measurable
  refine ⟨hmeas, ?_⟩
  rw [Circle.haarProb_pi_eq n]
  have hpi : volume.restrict (unitCubeIoc n) =
      Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have hinter : Set.univ.pi s ∩ unitCubeIoc n =
        Set.univ.pi fun j ↦ s j ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
      ext x; simp [unitCubeIoc, forall_and]
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, volume_pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Measure.restrict_apply (hs j)]
  rw [hpi]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin n → ℝ) j ↦ circleExpTwoPi (x j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j ↦ circleExpTwoPi ⁻¹' s j := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.map_apply continuous_circleExpTwoPi.measurable (hs j),
    measurePreserving_circleExpTwoPi.map_eq]

/-- The Haar probability integral of a continuous function on the polytorus $\mathbb{T}^n$ equals
the Lebesgue integral over the centered unit cube $[-1/2, 1/2]^n$ under the coordinatewise
parametrization $x \mapsto (e^{2\pi i x_j})_{j = 1}^n$. -/
theorem integral_haarProb_torus_eq_setIntegral_cube {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin n → Circle) → E} (hf : Continuous f) :
    ∫ z : Fin n → Circle, f z ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ x in Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        f (fun j ↦ Circle.exp (2 * Real.pi * x j)) := by
  have hmp := measurePreserving_torusExpTwoPi n
  have hcont : Continuous (fun (x : Fin n → ℝ) j ↦ circleExpTwoPi (x j)) :=
    continuous_pi fun j ↦ continuous_circleExpTwoPi.comp (continuous_apply j)
  rw [← hmp.map_eq, integral_map hcont.measurable.aemeasurable hf.aestronglyMeasurable]
  exact setIntegral_congr_set Measure.pi_Ioc_ae_eq_pi_Icc

/-! ### 2. Babenko Upper Bound via Dyadic Shells and Parseval Shift Bounds -/

private def dirichletSum {n : ℕ} (S : Finset (Fin n → ℤ)) (z : Fin n → Circle) : ℂ :=
  ∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)

private lemma continuous_dirichletSum {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Continuous (dirichletSum S) := by
  classical
  unfold dirichletSum
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine Continuous.add ?_ ih
    have hterm : ∀ j : Fin n, Continuous fun z : Fin n → Circle ↦ (z j : ℂ) ^ (a j) := fun j ↦ by
      have hpow : Continuous fun w : Circle ↦ w ^ (a j) := continuous_zpow (G := Circle) (a j)
      have h : (fun z : Fin n → Circle ↦ (z j : ℂ) ^ (a j)) =
          (fun w : Circle ↦ (w : ℂ)) ∘ (fun w : Circle ↦ w ^ (a j)) ∘ fun z ↦ z j :=
        funext fun z ↦ by simp [Circle.coe_zpow]
      rw [h]
      exact (continuous_subtypeVal.comp hpow).comp (continuous_apply j)
    suffices ∀ t : Finset (Fin n), Continuous fun z : Fin n → Circle ↦ ∏ j ∈ t, (z j : ℂ) ^ (a j)
      from this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j t hj iht =>
      simp_rw [Finset.prod_insert hj]
      exact (hterm j).mul iht

private lemma integral_norm_sq_shift_mul_dirichletSum {n : ℕ} (S : Finset (Fin n → ℤ))
    (k : Fin n) (h : ℕ) :
    ∫ z : Fin n → Circle, ‖((z k : ℂ) ^ h - 1) * dirichletSum S z‖ ^ 2
        ∂TauCeti.haarProb (Fin n → Circle) =
      (2 : ℝ) * ((S \ S.image (· + Function.update (0 : Fin n → ℤ) k (h : ℤ))).card : ℝ) := by
  classical
  let e : Fin n → ℤ := Function.update (0 : Fin n → ℤ) k (h : ℤ)
  let S' : Finset (Fin n → ℤ) := S.image (· + e)
  let U : Finset (Fin n → ℤ) := S ∪ S'
  let χOf : (Fin n → ℤ) → PontryaginDual (Fin n → Circle) :=
    fun α ↦ PaperLib.PontryaginDual.piChar fun j ↦ PontryaginDual.zpowHom (α j)
  let c : (Fin n → ℤ) → ℂ := fun α ↦ (if α ∈ S' then 1 else 0) - (if α ∈ S then 1 else 0)
  let cDual : PontryaginDual (Fin n → Circle) → ℂ := fun γ ↦
    if hγ : ∃ α : Fin n → ℤ, χOf α = γ then c hγ.choose else 0
  have hcDual_apply : ∀ α : Fin n → ℤ, cDual (χOf α) = c α := fun α ↦ by
    have hex : ∃ β : Fin n → ℤ, χOf β = χOf α := ⟨α, rfl⟩
    simp only [cDual, hex, ↓reduceDIte]
    exact congrArg c (PontryaginDual.piChar_zpowHom_injective hex.choose_spec)
  have hfun : ∀ z : Fin n → Circle,
      ((z k : ℂ) ^ h - 1) * dirichletSum S z =
        (∑ γ ∈ PontryaginDual.torusSpectrum U,
          cDual γ • PontryaginDual.toContinuousMap γ : C(Fin n → Circle, ℂ)) z := fun z ↦ by
    have hspec :
        (∑ γ ∈ PontryaginDual.torusSpectrum U,
          cDual γ • PontryaginDual.toContinuousMap γ : C(Fin n → Circle, ℂ)) z =
        ∑ α ∈ U, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) := by
      rw [FunLike.coe_sum, Finset.sum_apply, PontryaginDual.torusSpectrum_def,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, smul_apply,
        PontryaginDual.toContinuousMap_apply, smul_eq_mul]
      rw [hcDual_apply α]
      congr 1
      change ((PaperLib.PontryaginDual.piChar
        (fun j ↦ PontryaginDual.zpowHom (α j)) z : Circle) : ℂ) = _
      rw [PaperLib.PontryaginDual.piChar_apply]
      have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → Circle),
          ((∏ j ∈ s, f j : Circle) : ℂ) = ∏ j ∈ s, (f j : ℂ) := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => exact Circle.coe_one
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [PontryaginDual.zpowHom_apply, Circle.coe_zpow]
    rw [hspec]
    have hsplit : ∑ α ∈ U, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) =
        (∑ α ∈ S', ∏ j : Fin n, (z j : ℂ) ^ (α j)) -
          (∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)) := by
      have hsub : ∀ α : Fin n → ℤ,
          c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) =
            (if α ∈ S' then ∏ j : Fin n, (z j : ℂ) ^ (α j) else 0) -
              (if α ∈ S then ∏ j : Fin n, (z j : ℂ) ^ (α j) else 0) := fun α ↦ by
        simp only [c]; split_ifs <;> ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_filter]
      have hf1 : U.filter (· ∈ S') = S' := by
        ext α; simp [U]
      have hf2 : U.filter (· ∈ S) = S := by
        ext α; simp [U]
      rw [hf1, hf2]
    rw [hsplit, sub_mul, one_mul]
    congr 1
    · rw [dirichletSum, Finset.mul_sum, Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hprod_mul :
          (z k : ℂ) ^ h * ∏ j : Fin n, (z j : ℂ) ^ (α j) =
            ∏ j : Fin n, (z j : ℂ) ^ ((α + e) j) := by
        have hzk : (z k : ℂ) ^ h = ∏ j : Fin n, (z j : ℂ) ^ (e j) := by
          rw [Finset.prod_eq_single k]
          · simp [e]
          · intro j _ hjk; simp [e, hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hzk, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero (z j)), mul_comm]
      exact hprod_mul
  simp_rw [hfun]
  rw [PaperLib.PontryaginDual.integral_norm_sq_sum_smul_toContinuousMap,
    PontryaginDual.torusSpectrum_def, Finset.sum_map]
  have hsum_c :
      (∑ α ∈ U, ‖cDual (χOf α)‖ ^ 2) = ((S' \ S).card : ℝ) + ((S \ S').card : ℝ) := by
    have hterm : ∀ α ∈ U, ‖cDual (χOf α)‖ ^ 2 =
        (if α ∈ S' \ S then (1 : ℝ) else 0) + (if α ∈ S \ S' then (1 : ℝ) else 0) := fun α _ ↦ by
      rw [hcDual_apply α]
      simp only [c, Finset.mem_sdiff]
      by_cases h1 : α ∈ S' <;> by_cases h2 : α ∈ S <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    have hf1 : U.filter (· ∈ S' \ S) = S' \ S := by
      ext α; simp only [Finset.mem_filter, Finset.mem_sdiff, U, Finset.mem_union]; tauto
    have hf2 : U.filter (· ∈ S \ S') = S \ S' := by
      ext α; simp only [Finset.mem_filter, Finset.mem_sdiff, U, Finset.mem_union]; tauto
    rw [hf1, hf2]
  have hcard_eq : (S' \ S).card = (S \ S').card := by
    have hS'card : S'.card = S.card :=
      Finset.card_image_of_injective S fun a b hab ↦ add_right_cancel hab
    have h1 := Finset.card_sdiff_add_card_inter S' S
    have h2 := Finset.card_sdiff_add_card_inter S S'
    rw [Finset.inter_comm] at h1
    omega
  rw [show (∑ x ∈ U, ‖cDual ((⟨χOf, PontryaginDual.piChar_zpowHom_injective⟩ : _ ↪ _) x)‖ ^ 2) =
      ∑ α ∈ U, ‖cDual (χOf α)‖ ^ 2 from rfl, hsum_c, hcard_eq]
  ring

private lemma card_sdiff_shift_euclideanBall_le {n m : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ α : Fin n → ℤ, α ∈ S ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2)
    (k : Fin n) (h : ℕ) :
    (S \ S.image (· + Function.update (0 : Fin n → ℤ) k (h : ℤ))).card ≤
      h * (2 * m + 1) ^ (n - 1) := by
  classical
  let e : Fin n → ℤ := Function.update (0 : Fin n → ℤ) k (h : ℤ)
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let Rest := {i : Fin n // i ≠ k}
  let target : Finset ((Rest → ℤ) × ℕ) :=
    (Fintype.piFinset fun _ : Rest ↦ I) ×ˢ Finset.range h
  let LOf : (Fin n → ℤ) → ℕ := fun α ↦
    ⌊Real.sqrt ((m : ℝ) ^ 2 - ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2)⌋₊
  let ψ : (Fin n → ℤ) → (Rest → ℤ) × ℕ := fun α ↦
    (fun i ↦ α i.val, (α k + (LOf α : ℤ)).toNat)
  have hL_iff : ∀ (α : Fin n → ℤ) (t : ℤ),
      ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 →
      ((t : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 ↔
        |t| ≤ (LOf α : ℤ)) := fun α t hrem ↦ by
    set R : ℝ := (m : ℝ) ^ 2 - ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2
    have hR : 0 ≤ R := sub_nonneg.mpr hrem
    have h1 : (t : ℝ) ^ 2 ≤ R ↔ |(t : ℝ)| ≤ Real.sqrt R := by
      rw [← sq_abs (t : ℝ), Real.le_sqrt (abs_nonneg _) hR]
    have h2 : |(t : ℝ)| ≤ Real.sqrt R ↔ (|t|.toNat : ℝ) ≤ Real.sqrt R := by
      have hcast : (|t|.toNat : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg t), Int.cast_abs]
      rw [hcast]
    have h3 : (|t|.toNat : ℝ) ≤ Real.sqrt R ↔ |t|.toNat ≤ ⌊Real.sqrt R⌋₊ :=
      (Nat.le_floor_iff (Real.sqrt_nonneg R)).symm
    have h4 : |t|.toNat ≤ ⌊Real.sqrt R⌋₊ ↔ |t| ≤ (⌊Real.sqrt R⌋₊ : ℤ) := by
      constructor
      · intro hle; have := Int.ofNat_le.mpr hle
        rwa [Int.toNat_of_nonneg (abs_nonneg t)] at this
      · intro hle; omega
    exact h1.trans (h2.trans (h3.trans h4))
  have hmaps : Set.MapsTo ψ (S \ S.image (· + e) : Finset (Fin n → ℤ)) target := by
    intro α hα
    rw [Finset.mem_coe, Finset.mem_sdiff] at hα
    have hαS := (hS α).mp hα.1
    have hsum_split : ∑ j : Fin n, (α j : ℝ) ^ 2 =
        (α k : ℝ) ^ 2 + ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrem : ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (α k : ℝ)]
    have hαk_le : |α k| ≤ (LOf α : ℤ) :=
      (hL_iff α (α k) hrem).mp (by linarith)
    have hnot : α - e ∉ S :=
      fun hmem ↦ hα.2 <| Finset.mem_image.mpr ⟨α - e, hmem, sub_add_cancel α e⟩
    have hnot_sq : ¬ ((α k - (h : ℤ) : ℤ) : ℝ) ^ 2 ≤
        (m : ℝ) ^ 2 - ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 := by
      intro hle
      apply hnot
      rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k, ((α - e) j : ℝ) ^ 2 =
          ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [e, hjk]
      have hk_val : ((α - e) k : ℝ) = ((α k - (h : ℤ) : ℤ) : ℝ) := by
        simp [e]
      rw [hrest, hk_val]
      linarith
    have hgt : (LOf α : ℤ) < |α k - (h : ℤ)| :=
      not_le.mp fun hle ↦ hnot_sq ((hL_iff α (α k - (h : ℤ)) hrem).mpr hle)
    have hlow : -(LOf α : ℤ) ≤ α k := (abs_le.mp hαk_le).1
    have hhi : α k ≤ (LOf α : ℤ) := (abs_le.mp hαk_le).2
    have hlt_h : α k + (LOf α : ℤ) < (h : ℤ) := by
      by_contra hge
      push Not at hge
      have habs_le : |α k - (h : ℤ)| ≤ (LOf α : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      omega
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hi_sq : (α i.val : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (α j : ℝ)) (Finset.mem_univ i.val)).trans hαS
      have habs_i : |(α i.val : ℝ)| ≤ (m : ℝ) := by
        have : |(α i.val : ℝ)| ^ 2 ≤ (m : ℝ) ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (α i.val : ℝ), Nat.cast_nonneg (α := ℝ) m]
      have habs_int : |α i.val| ≤ (m : ℤ) := by exact_mod_cast habs_i
      exact abs_le.mp habs_int
    · dsimp only [ψ]; omega
  have hinj : Set.InjOn ψ (S \ S.image (· + e) : Finset (Fin n → ℤ)) := by
    intro α hα β hβ hEq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hα hβ
    have hrest_eq : ∀ i : Fin n, i ≠ k → α i = β i := fun i hi ↦
      congrFun (congrArg Prod.fst hEq) ⟨i, hi⟩
    have hL_eq : LOf α = LOf β := by
      dsimp only [LOf]
      congr 3
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hrest_eq j (Finset.mem_erase.mp hj).1]
    have hsum_α := (hS α).mp hα.1
    have hsum_β := (hS β).mp hβ.1
    have hrem_α : ∑ j ∈ Finset.univ.erase k, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_α
      nlinarith [sq_nonneg (α k : ℝ)]
    have hrem_β : ∑ j ∈ Finset.univ.erase k, (β j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_β
      nlinarith [sq_nonneg (β k : ℝ)]
    have hαk : -(LOf α : ℤ) ≤ α k :=
      (abs_le.mp ((hL_iff α (α k) hrem_α).mp (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_α; linarith))).1
    have hβk : -(LOf β : ℤ) ≤ β k :=
      (abs_le.mp ((hL_iff β (β k) hrem_β).mp (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_β; linarith))).1
    have hnat_eq : (α k + (LOf α : ℤ)).toNat = (β k + (LOf β : ℤ)).toNat :=
      congrArg Prod.snd hEq
    have hk_eq : α k = β k := by omega
    funext i
    by_cases hi : i = k
    · subst hi; exact hk_eq
    · exact hrest_eq i hi
  have hle := Finset.card_le_card_of_injOn ψ hmaps hinj
  have hcard_target : target.card = (2 * m + 1) ^ (n - 1) * h := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Finset.card_range]
    have hIcard : I.card = 2 * m + 1 := by
      dsimp only [I]; rw [Int.card_Icc]; omega
    have hRest : Fintype.card Rest = n - 1 := by
      dsimp only [Rest]
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {i : Fin n // i = k} = 1 := Fintype.card_unique
      omega
    rw [hIcard, hRest]
  rw [hcard_target, mul_comm] at hle
  exact hle

/-- Cauchy–Schwarz inequality $(\int_s f \, d\mu)^2 \le \mu(s) \int_s f^2 \, d\mu$ for a real
function integrable together with its square on a finite-measure set $s$. -/
theorem sq_setIntegral_le_volume_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {f : α → ℝ}
    (hf : IntegrableOn f s μ) (hf2 : IntegrableOn (fun x ↦ f x ^ 2) s μ) :
    (∫ x in s, f x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ := by
  have hcs : ∀ t : ℝ, 0 ≤ t ^ 2 * μ.real s - 2 * t * (∫ x in s, f x ∂μ) +
      ∫ x in s, f x ^ 2 ∂μ := fun t ↦ by
    have hnn : 0 ≤ ∫ x in s, (t - f x) ^ 2 ∂μ :=
      setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ sq_nonneg _)
    have hconst : IntegrableOn (fun _ : α ↦ t ^ 2) s μ :=
      integrableOn_const hs
    have hmid : IntegrableOn (fun x : α ↦ 2 * t * f x) s μ := hf.const_mul (2 * t)
    have hsub : IntegrableOn (fun x : α ↦ t ^ 2 - 2 * t * f x) s μ := hconst.sub hmid
    have hexp : ∫ x in s, (t - f x) ^ 2 ∂μ =
        ∫ x in s, ((t ^ 2 - 2 * t * f x) + f x ^ 2) ∂μ := by
      congr 1; ext x; ring
    rw [hexp, integral_add hsub hf2, integral_sub hconst hmid, setIntegral_const,
      smul_eq_mul, mul_comm (μ.real s), integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ s)) with h0 | hpos
  · have hμ0 : μ s = 0 := ((ENNReal.toReal_eq_zero_iff (μ s)).mp h0.symm).resolve_right hs
    rw [Measure.restrict_eq_zero.mpr hμ0]
    simp [Measure.real, hμ0]
  · have h := hcs ((∫ x in s, f x ∂μ) / μ.real s)
    have hne : μ.real s ≠ 0 := hpos.ne'
    have hmul : 0 ≤ μ.real s * (((∫ x in s, f x ∂μ) / μ.real s) ^ 2 * μ.real s -
        2 * ((∫ x in s, f x ∂μ) / μ.real s) * (∫ x in s, f x ∂μ) +
        ∫ x in s, f x ^ 2 ∂μ) := mul_nonneg hpos.le h
    have hsimp : μ.real s * (((∫ x in s, f x ∂μ) / μ.real s) ^ 2 * μ.real s -
        2 * ((∫ x in s, f x ∂μ) / μ.real s) * (∫ x in s, f x ∂μ) +
        ∫ x in s, f x ^ 2 ∂μ) =
        μ.real s * (∫ x in s, f x ^ 2 ∂μ) - (∫ x in s, f x ∂μ) ^ 2 := by
      field_simp [hne]; ring
    linarith

private lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (ht : MeasurableSet t) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ) :
    ∫ x in s ∪ t, f x ∂μ ≤ (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  have hunion : s ∪ t = (s \ t) ∪ t := (Set.sdiff_union_self).symm
  rw [hunion, setIntegral_union disjoint_sdiff_left ht (hfs.mono_set sdiff_subset) hft]
  exact add_le_add
    (setIntegral_mono_set hfs (ae_of_all _ hf_nn) (Eventually.of_forall sdiff_subset)) le_rfl

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma two_le_norm_sq_circleExpTwoPi_zpow_sub_one {x : ℝ} {h : ℕ}
    (hlo : (1 / 4 : ℝ) ≤ (h : ℝ) * |x|) (hhi : (h : ℝ) * |x| ≤ 1 / 2) :
    (2 : ℝ) ≤ ‖(circleExpTwoPi x : ℂ) ^ h - 1‖ ^ 2 := by
  have hθ : (circleExpTwoPi x : ℂ) ^ h =
      Complex.exp ((2 * Real.pi * (h : ℝ) * x : ℝ) * Complex.I) := by
    rw [circleExpTwoPi, ← Circle.coe_pow, ← Circle.exp_nsmul, Circle.coe_exp]
    simp only [nsmul_eq_mul]
    congr 1; push_cast; ring
  rw [hθ]
  set θ : ℝ := 2 * Real.pi * (h : ℝ) * x
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcos_nonpos : Real.cos θ ≤ 0 := by
    rw [← Real.cos_abs]
    have habs : |θ| = 2 * Real.pi * ((h : ℝ) * |x|) := by
      dsimp only [θ]
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg (Nat.cast_nonneg h),
        mul_assoc]
    rw [habs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  linarith

/-- **Babenko–Yudin Upper Bound for Spherical Polytorus Lebesgue Constants**: for every dimension
$n \ge 2$ and every integer $m \ge 1$, the $L^1(\mathbb{T}^n)$ norm of the spherical Dirichlet
kernel of radius $m$ satisfies
$$\int_{\mathbb{T}^n} \Bigl|\sum_{\alpha \in S} z^\alpha\Bigr| \, d\mu_{\mathbb{T}^n}(z) \le
  \bigl(1 + 4 \sqrt{n} \cdot 3^{(n - 1) / 2}\bigr) m^{(n - 1) / 2}.$$ -/
theorem integral_norm_sphericalDirichlet_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (S : Finset (Fin n → ℤ))
    (hS : ∀ α : Fin n → ℤ, α ∈ S ↔ ∑ j : Fin n, (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
    (∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) ≤
      (1 + 4 * Real.sqrt (n : ℝ) * (3 : ℝ) ^ (((n : ℝ) - 1) / 2)) *
        (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hcontD : Continuous (dirichletSum S) := continuous_dirichletSum S
  have hcontN : Continuous fun z : Fin n → Circle ↦ ‖dirichletSum S z‖ := hcontD.norm
  change (∫ z : Fin n → Circle, ‖dirichletSum S z‖ ∂TauCeti.haarProb (Fin n → Circle)) ≤ _
  rw [integral_haarProb_torus_eq_setIntegral_cube hcontN]
  let f : (Fin n → ℝ) → ℝ := fun x ↦ ‖dirichletSum S (fun j ↦ circleExpTwoPi (x j))‖
  have hf_cont : Continuous f :=
    hcontN.comp (continuous_pi fun j ↦ continuous_circleExpTwoPi.comp (continuous_apply j))
  let Q : ℕ → Set (Fin n → ℝ) := fun j ↦
    Set.univ.pi fun _ : Fin n ↦
      Set.Icc (-(2 : ℝ) ^ (-(j + 1 : ℤ))) ((2 : ℝ) ^ (-(j + 1 : ℤ)))
  let A : ℕ → Set (Fin n → ℝ) := fun j ↦
    Q j \ Set.univ.pi fun _ : Fin n ↦
      Set.Ioo (-(2 : ℝ) ^ (-(j + 2 : ℤ))) ((2 : ℝ) ^ (-(j + 2 : ℤ)))
  have hQ0 : Q 0 = unitCubePi n := by
    ext x
    simp only [Q, unitCubePi, Set.mem_univ_pi, Set.mem_Icc]
    simp [neg_div]
  have hQ_compact : ∀ j, IsCompact (Q j) := fun j ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQ_meas : ∀ j, MeasurableSet (Q j) := fun j ↦ (hQ_compact j).measurableSet
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦
    (hQ_meas j).diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hQ_sub : ∀ j, Q j ⊆ unitCubePi n := fun j x hx i _ ↦ by
    have hpow : (2 : ℝ) ^ (-(j + 1 : ℤ)) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (-(j + 1 : ℤ)) = ((2 : ℝ) ^ (j + 1))⁻¹ := by
        rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
      rw [h1, one_div]
      refine inv_anti₀ two_pos ?_
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hxi := hx i trivial
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hA_sub : ∀ j, A j ⊆ unitCubePi n := fun j ↦ sdiff_subset.trans (hQ_sub j)
  have hQ_vol : ∀ j, volume.real (Q j) = (2 : ℝ) ^ (-(n * j : ℤ)) := fun j ↦ by
    have hmeas : volume (Q j) = ENNReal.ofReal ((2 : ℝ) ^ (-(n * j : ℤ))) := by
      dsimp only [Q]
      rw [volume_pi_pi]
      simp only [Real.volume_Icc]
      have hlen : (2 : ℝ) ^ (-(j + 1 : ℤ)) - -((2 : ℝ) ^ (-(j + 1 : ℤ))) =
          (2 : ℝ) ^ (-(j : ℤ)) := by
        rw [sub_neg_eq_add, ← two_mul, show -(j + 1 : ℤ) = -(j : ℤ) - 1 by omega,
          zpow_sub₀ two_ne_zero, zpow_one]
        ring
      simp_rw [hlen]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
      congr 2; ring
    rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity)]
  have hA_vol_le : ∀ j, volume.real (A j) ≤ (2 : ℝ) ^ (-(n * j : ℤ)) := fun j ↦ by
    rw [← hQ_vol j]
    exact measureReal_mono sdiff_subset (hQ_compact j).measure_lt_top.ne
  -- Step 1: L^1 bound on each dyadic shell A j
  have hshell : ∀ j : ℕ,
      ∫ x in A j, f x ≤
        Real.sqrt (n : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j *
          (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) := fun j ↦ by
    let h : ℕ := 2 ^ j
    have h2_le : ∀ x ∈ A j,
        (2 : ℝ) ≤ ∑ k : Fin n, ‖(circleExpTwoPi (x k) : ℂ) ^ h - 1‖ ^ 2 := fun x hx ↦ by
      have hxQ : x ∈ Q j := hx.1
      have hxnot : ¬ ∀ k : Fin n, x k ∈ Set.Ioo (-(2 : ℝ) ^ (-(j + 2 : ℤ)))
          ((2 : ℝ) ^ (-(j + 2 : ℤ))) := fun hall ↦ hx.2 fun k _ ↦ hall k
      push Not at hxnot
      obtain ⟨k, hk⟩ := hxnot
      have hxk_hi : |x k| ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) := abs_le.mpr (hxQ k trivial)
      have hxk_lo : (2 : ℝ) ^ (-(j + 2 : ℤ)) ≤ |x k| := by
        by_contra hlt; push Not at hlt
        exact hk (abs_lt.mp hlt)
      have hh_cast : (h : ℝ) = (2 : ℝ) ^ (j : ℤ) := by
        simp [h]
      have hlo : (1 / 4 : ℝ) ≤ (h : ℝ) * |x k| := by
        rw [hh_cast]
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (-(j + 2 : ℤ)) := by
              rw [← zpow_add₀ two_ne_zero, show (j : ℤ) + -(j + 2 : ℤ) = -2 by omega]
              norm_num
          _ ≤ (2 : ℝ) ^ (j : ℤ) * |x k| := mul_le_mul_of_nonneg_left hxk_lo (by positivity)
      have hhi : (h : ℝ) * |x k| ≤ 1 / 2 := by
        rw [hh_cast]
        calc (2 : ℝ) ^ (j : ℤ) * |x k|
            ≤ (2 : ℝ) ^ (j : ℤ) * (2 : ℝ) ^ (-(j + 1 : ℤ)) :=
              mul_le_mul_of_nonneg_left hxk_hi (by positivity)
          _ = 1 / 2 := by
              rw [← zpow_add₀ two_ne_zero, show (j : ℤ) + -(j + 1 : ℤ) = -1 by omega]
              norm_num
      exact (two_le_norm_sq_circleExpTwoPi_zpow_sub_one hlo hhi).trans
        (Finset.single_le_sum (f := fun i : Fin n ↦ ‖(circleExpTwoPi (x i) : ℂ) ^ h - 1‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k))
    have hL2 : ∫ x in A j, f x ^ 2 ≤ (n : ℝ) * (h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1) := by
      have hcont_term : ∀ k : Fin n, Continuous fun x : Fin n → ℝ ↦
          ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
            dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 := fun k ↦ by
        have h1 : Continuous fun z : Fin n → Circle ↦
            ‖((z k : ℂ) ^ h - 1) * dirichletSum S z‖ ^ 2 := by
          have hzk : Continuous fun z : Fin n → Circle ↦ (z k : ℂ) ^ h - 1 :=
            ((continuous_subtypeVal.comp (continuous_apply k)).pow h).sub continuous_const
          exact ((hzk.mul hcontD).norm).pow 2
        exact h1.comp (continuous_pi fun i ↦ continuous_circleExpTwoPi.comp (continuous_apply i))
      have hint_term : ∀ k : Fin n, IntegrableOn (fun x : Fin n → ℝ ↦
          ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
            dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2) (unitCubePi n) := fun k ↦
        (hcont_term k).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have h2f : ∫ x in A j, (2 : ℝ) * f x ^ 2 ≤
          ∑ k : Fin n, ∫ x in unitCubePi n,
            ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
              dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 := by
        have hstep1 : ∫ x in A j, (2 : ℝ) * f x ^ 2 ≤
            ∫ x in A j, ∑ k : Fin n,
              ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
                dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 := by
          refine setIntegral_mono_on
            (((hf_cont.pow 2).const_mul 2).continuousOn.integrableOn_compact
              (hQ_compact j) |>.mono_set sdiff_subset)
            (integrable_finset_sum_aux Finset.univ fun k _ ↦ (hint_term k).mono_set (hA_sub j))
            (hA_meas j) fun x hx ↦ ?_
          have hmul := mul_le_mul_of_nonneg_right (h2_le x hx) (sq_nonneg (f x))
          rw [Finset.sum_mul] at hmul
          refine hmul.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [norm_mul, mul_pow]
        have hstep2 : ∫ x in A j, ∑ k : Fin n,
              ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
                dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 ≤
            ∫ x in unitCubePi n, ∑ k : Fin n,
              ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
                dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 :=
          setIntegral_mono_set (integrable_finset_sum_aux Finset.univ fun k _ ↦ hint_term k)
            (ae_of_all _ fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Eventually.of_forall (hA_sub j))
        rw [integral_finset_sum_aux Finset.univ fun k _ ↦ hint_term k] at hstep2
        exact hstep1.trans hstep2
      have hparseval : ∀ k : Fin n,
          ∫ x in unitCubePi n,
            ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
              dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 ≤
            (2 : ℝ) * ((h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1)) := fun k ↦ by
        have hcont_k : Continuous fun z : Fin n → Circle ↦
            ‖((z k : ℂ) ^ h - 1) * dirichletSum S z‖ ^ 2 :=
          ((((continuous_subtypeVal.comp (continuous_apply k)).pow h).sub
            continuous_const).mul hcontD).norm.pow 2
        have hcube := integral_haarProb_torus_eq_setIntegral_cube hcont_k
        change _ = ∫ x in unitCubePi n,
            ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
              dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2 at hcube
        rw [← hcube, integral_norm_sq_shift_mul_dirichletSum S k h]
        have hcard := card_sdiff_shift_euclideanBall_le (by omega : 1 ≤ n) S hS k h
        have hcardR : ((S \ S.image (· + Function.update (0 : Fin n → ℤ) k (h : ℤ))).card : ℝ) ≤
            (h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1) := by exact_mod_cast hcard
        linarith
      have hsum_le :
          (∑ k : Fin n, ∫ x in unitCubePi n,
            ‖((circleExpTwoPi (x k) : ℂ) ^ h - 1) *
              dirichletSum S (fun i ↦ circleExpTwoPi (x i))‖ ^ 2) ≤
          (n : ℝ) * ((2 : ℝ) * ((h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1))) := by
        calc ∑ k : Fin n, _ ≤ ∑ _k : Fin n, (2 : ℝ) * ((h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1)) :=
              Finset.sum_le_sum fun k _ ↦ hparseval k
          _ = (n : ℝ) * ((2 : ℝ) * ((h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      rw [integral_const_mul] at h2f
      linarith
    have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq (μ := volume) (s := A j)
      (lt_of_le_of_lt (measure_mono sdiff_subset) (hQ_compact j).measure_lt_top).ne
      (hf_cont.continuousOn.integrableOn_compact (hQ_compact j) |>.mono_set sdiff_subset)
      ((hf_cont.pow 2).continuousOn.integrableOn_compact (hQ_compact j) |>.mono_set sdiff_subset)
    have hprod_le : (∫ x in A j, f x) ^ 2 ≤
        (Real.sqrt (n : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j *
          (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) ^ 2 := by
      have h1 : volume.real (A j) * (∫ x in A j, f x ^ 2) ≤
          (2 : ℝ) ^ (-(n * j : ℤ)) * ((n : ℝ) * (h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1)) :=
        mul_le_mul (hA_vol_le j) hL2 (setIntegral_nonneg (hA_meas j) fun _ _ ↦ sq_nonneg _)
          (by positivity)
      have h2 : (2 : ℝ) ^ (-(n * j : ℤ)) * ((n : ℝ) * (h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1)) =
          (n : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) * j : ℤ)) * (2 * (m : ℝ) + 1) ^ (n - 1) := by
        have hh_z : (h : ℝ) = (2 : ℝ) ^ (j : ℤ) := by simp [h]
        rw [hh_z]
        have hexp : (2 : ℝ) ^ (-(n * j : ℤ)) * (2 : ℝ) ^ (j : ℤ) =
            (2 : ℝ) ^ (-((n - 1 : ℕ) * j : ℤ)) := by
          rw [← zpow_add₀ two_ne_zero]
          congr 1
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          push_cast [hn1]; ring
        calc (2 : ℝ) ^ (-(n * j : ℤ)) *
              ((n : ℝ) * (2 : ℝ) ^ (j : ℤ) * (2 * (m : ℝ) + 1) ^ (n - 1))
            = (n : ℝ) * ((2 : ℝ) ^ (-(n * j : ℤ)) * (2 : ℝ) ^ (j : ℤ)) *
                (2 * (m : ℝ) + 1) ^ (n - 1) := by ring
          _ = (n : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) * j : ℤ)) *
                (2 * (m : ℝ) + 1) ^ (n - 1) := by rw [hexp]
      have h3 : (2 : ℝ) ^ (-((n - 1 : ℕ) * j : ℤ)) ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have hle : j ≤ (n - 1) * j := Nat.le_mul_of_pos_left j (by omega)
        omega
      have h4 : (n : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) * (2 * (m : ℝ) + 1) ^ (n - 1) =
          (Real.sqrt (n : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j *
            (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hpow2 : (((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j) ^ 2 = (2 : ℝ) ^ (-(j : ℤ)) := by
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_intCast]
          congr 1; push_cast; ring
        have hpowm : ((2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) ^ 2 =
            (2 * (m : ℝ) + 1) ^ (n - 1) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (((n : ℝ) - 1) / 2) * (2 : ℕ) = ((n - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
            Real.rpow_natCast]
        rw [hpow2, hpowm]
      calc (∫ x in A j, f x) ^ 2 ≤ volume.real (A j) * ∫ x in A j, f x ^ 2 := hcs
        _ ≤ (2 : ℝ) ^ (-(n * j : ℤ)) * ((n : ℝ) * (h : ℝ) * (2 * (m : ℝ) + 1) ^ (n - 1)) := h1
        _ = (n : ℝ) * (2 : ℝ) ^ (-((n - 1 : ℕ) * j : ℤ)) * (2 * (m : ℝ) + 1) ^ (n - 1) := h2
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) * (2 * (m : ℝ) + 1) ^ (n - 1) := by gcongr
        _ = _ := h4
    exact le_of_sq_le_sq hprod_le (by positivity)
  -- Step 2: Cover unitCubePi n by Q J and shells A 0, ..., A (J - 1) with J = 2 * m + 1
  let J : ℕ := 2 * m + 1
  have hcover : ∀ k : ℕ,
      ∫ x in Q 0, f x ≤ (∫ x in Q k, f x) + ∑ j ∈ Finset.range k, ∫ x in A j, f x := by
    intro k
    induction k with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have hsplit : Q r ⊆ Q (r + 1) ∪ A r := by
        intro x hx
        by_cases hmem : x ∈ Set.univ.pi fun _ : Fin n ↦
            Set.Ioo (-(2 : ℝ) ^ (-(r + 2 : ℤ))) ((2 : ℝ) ^ (-(r + 2 : ℤ)))
        · exact Or.inl fun i _ ↦ Set.Ioo_subset_Icc_self (hmem i trivial)
        · exact Or.inr ⟨hx, hmem⟩
      have hstep : ∫ x in Q r, f x ≤ (∫ x in Q (r + 1), f x) + ∫ x in A r, f x := by
        have hint_u : IntegrableOn f (Q (r + 1) ∪ A r) :=
          (hf_cont.continuousOn.integrableOn_compact (hQ_compact (r + 1))).union
            (hf_cont.continuousOn.integrableOn_compact (hQ_compact r) |>.mono_set sdiff_subset)
        calc ∫ x in Q r, f x ≤ ∫ x in Q (r + 1) ∪ A r, f x :=
              setIntegral_mono_set hint_u (ae_of_all _ fun _ ↦ norm_nonneg _)
                (Eventually.of_forall hsplit)
          _ ≤ (∫ x in Q (r + 1), f x) + ∫ x in A r, f x :=
              setIntegral_union_le_of_nonneg (hA_meas r) (fun _ ↦ norm_nonneg _)
                (hf_cont.continuousOn.integrableOn_compact (hQ_compact (r + 1)))
                (hf_cont.continuousOn.integrableOn_compact (hQ_compact r) |>.mono_set sdiff_subset)
      linarith
  have hinner : ∫ x in Q J, f x ≤ 1 := by
    have hcardS : (S.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ n := by
      have hsub : S ⊆ torusSymLInfBall m n := fun α hα ↦ by
        rw [mem_torusSymLInfBall]
        intro j
        have hj_sq : (α j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (α i : ℝ)) (Finset.mem_univ j)).trans
            ((hS α).mp hα)
        have habs : |(α j : ℝ)| ≤ (m : ℝ) := by
          have : |(α j : ℝ)| ^ 2 ≤ (m : ℝ) ^ 2 := by rwa [sq_abs]
          nlinarith [abs_nonneg (α j : ℝ), Nat.cast_nonneg (α := ℝ) m]
        exact_mod_cast habs
      have hle := Finset.card_le_card hsub
      rw [card_torusSymLInfBall] at hle
      exact_mod_cast hle
    have hf_le : ∀ x ∈ Q J, f x ≤ (2 * (m : ℝ) + 1) ^ n := fun x _ ↦ by
      dsimp only [f, dirichletSum]
      calc ‖∑ α ∈ S, ∏ j : Fin n, (circleExpTwoPi (x j) : ℂ) ^ (α j)‖
          ≤ ∑ α ∈ S, ‖∏ j : Fin n, (circleExpTwoPi (x j) : ℂ) ^ (α j)‖ := norm_sum_le _ _
        _ = (S.card : ℝ) := by
            have h1 : ∀ α ∈ S, ‖∏ j : Fin n, (circleExpTwoPi (x j) : ℂ) ^ (α j)‖ = 1 :=
              fun α _ ↦ by simp [norm_prod]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (2 * (m : ℝ) + 1) ^ n := hcardS
    have hbound : ∫ x in Q J, f x ≤ volume.real (Q J) * (2 * (m : ℝ) + 1) ^ n := by
      calc ∫ x in Q J, f x ≤ ∫ _x in Q J, (2 * (m : ℝ) + 1) ^ n :=
            setIntegral_mono_on (hf_cont.continuousOn.integrableOn_compact (hQ_compact J))
              (integrableOn_const (hQ_compact J).measure_lt_top.ne) (hQ_meas J) hf_le
        _ = volume.real (Q J) * (2 * (m : ℝ) + 1) ^ n := by rw [setIntegral_const, smul_eq_mul]
    rw [hQ_vol J] at hbound
    have h2J : (2 * (m : ℝ) + 1) ≤ (2 : ℝ) ^ J := by
      have hnat : 2 * m + 1 ≤ 2 ^ (2 * m + 1) := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hprod1 : (2 : ℝ) ^ (-(n * J : ℤ)) * (2 * (m : ℝ) + 1) ^ n ≤ 1 := by
      calc (2 : ℝ) ^ (-(n * J : ℤ)) * (2 * (m : ℝ) + 1) ^ n
          ≤ (2 : ℝ) ^ (-(n * J : ℤ)) * ((2 : ℝ) ^ J) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2J n) (by positivity)
        _ = 1 := by
            rw [← pow_mul, mul_comm J n, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            simp
    exact hbound.trans hprod1
  -- Step 3: Sum the geometric series and absorb (2m + 1) ≤ 3m
  have hgeom : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j ≤ 4 := by
    set r : ℝ := (2 : ℝ) ^ (-1 / 2 : ℝ)
    have hr_pos : 0 < r := by positivity
    have hr_sq : r ^ 2 = 1 / 2 := by
      dsimp only [r]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]
      norm_num
    have hr_le : r ≤ 3 / 4 := by
      have : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hr_sq]; norm_num
      exact le_of_sq_le_sq this (by norm_num)
    rw [geom_sum_eq (by linarith : r ≠ 1)]
    rw [div_le_iff_of_neg (by linarith : r - 1 < 0)]
    have hrJ_nn : 0 ≤ r ^ J := pow_nonneg hr_pos.le J
    nlinarith
  have hsum_shells :
      (∑ j ∈ Finset.range J, ∫ x in A j, f x) ≤
        4 * Real.sqrt (n : ℝ) * (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) := by
    calc ∑ j ∈ Finset.range J, ∫ x in A j, f x
        ≤ ∑ j ∈ Finset.range J,
            Real.sqrt (n : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j *
              (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) :=
          Finset.sum_le_sum fun j _ ↦ hshell j
      _ = (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ j) *
            (Real.sqrt (n : ℝ) * (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 4 * (Real.sqrt (n : ℝ) * (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = 4 * Real.sqrt (n : ℝ) * (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) := by ring
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pow_ge : 1 ≤ (m : ℝ) ^ (((n : ℝ) - 1) / 2) :=
    Real.one_le_rpow hm1 hexp_nn
  have h2m1 : (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) ≤
      (3 : ℝ) ^ (((n : ℝ) - 1) / 2) * (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hexp_nn
  have hmain := hcover J
  rw [hQ0] at hmain
  have hfin : ∫ x in unitCubePi n, f x ≤
      1 + 4 * Real.sqrt (n : ℝ) * (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    calc ∫ x in unitCubePi n, f x ≤ (∫ x in Q J, f x) + ∑ j ∈ Finset.range J, ∫ x in A j, f x :=
          hmain
      _ ≤ 1 + 4 * Real.sqrt (n : ℝ) * (2 * (m : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) := by linarith
      _ ≤ 1 + 4 * Real.sqrt (n : ℝ) * ((3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
            (m : ℝ) ^ (((n : ℝ) - 1) / 2)) := by gcongr
      _ = 1 + 4 * Real.sqrt (n : ℝ) * (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
            (m : ℝ) ^ (((n : ℝ) - 1) / 2) := by ring
  change (∫ x in unitCubePi n, f x) ≤ _
  nlinarith


end PaperLib.Fourier
