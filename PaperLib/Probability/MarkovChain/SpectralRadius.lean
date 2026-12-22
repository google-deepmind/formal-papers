module

public import PaperLib.Probability.MarkovChain.LazyKernel
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication

/-!
# Spectral Radius, Supermultiplicative Fekete Convergence, and $\rho$-Subharmonic Functions

For a discrete-time Markov transition kernel $\kappa$ on a measurable space $(S, \mathcal{S})$,
the **spectral radius** at a state $x \in S$ is
$\rho(\kappa, x) \coloneqq \limsup_{n \to \infty} \kappa^n(x, \{x\})^{1/n}$.
On irreducible chains, this convergence radius is positive, at most $1$, independent of the base
and target states, coincides with the true $n$-th root limit when $\kappa$ is aperiodic (via an
eventually-positive supermultiplicative Fekete lemma), and admits a strictly positive
$\rho$-subharmonic function $h : S \to (0, \infty)$ satisfying $\sum_y \kappa(x, \{y\})\,h(y) \le
\rho\,h(x)$ (Pruitt–Vere-Jones).

## Main declarations

- `Filter.rpow_le_sSup_of_supermultiplicative`,
  `Filter.rpow_le_liminf_of_supermultiplicative_of_eventually_pos`,
  `Filter.tendsto_rpow_of_supermultiplicative_of_eventually_pos`: eventually-positive
  supermultiplicative Fekete lemma for $a(n)^{1/n}$.
- `ProbabilityTheory.Kernel.spectralRadius`, `ProbabilityTheory.Kernel.spectralRadius_def`,
  `ProbabilityTheory.Kernel.spectralRadius_id`, `ProbabilityTheory.Kernel.spectralRadius_nonneg`,
  `ProbabilityTheory.Kernel.spectralRadius_le_one`, `ProbabilityTheory.Kernel.spectralRadius_pos`,
  `ProbabilityTheory.Kernel.spectralRadius_eq`,
  `ProbabilityTheory.Kernel.limsup_pow_apply_singleton_rpow_eq_spectralRadius`: spectral radius of
  a Markov kernel and its irreducibility properties.
- `ProbabilityTheory.Kernel.IsAperiodic.tendsto_pow_apply_singleton_rpow`,
  `ProbabilityTheory.Kernel.IsAperiodic.rpow_pow_apply_singleton_self_le_spectralRadius`,
  `ProbabilityTheory.Kernel.IsAperiodic.pow_apply_singleton_self_le_spectralRadius_pow`:
  aperiodic Fekete convergence and upper power bounds.
- `ProbabilityTheory.Kernel.exists_pos_subharmonic_of_isIrreducible`: Pruitt–Vere-Jones existence
  of a strictly positive $\rho$-subharmonic function on any irreducible Markov chain.
- `ProbabilityTheory.Kernel.spectralRadius_stdLazyKernel_cycleKernel_two`,
  `ProbabilityTheory.Kernel.exists_nontrivial_spectralRadius_one_witness`,
  `ProbabilityTheory.Kernel.spectralRadius_integerWalk_one_fifth_lt_one`,
  `ProbabilityTheory.Kernel.exists_nontrivial_spectralRadius_lt_one_witness`: concrete
  `[Nontrivial]` witnesses on `Fin 2` ($\rho = 1$) and `ℤ` ($\rho < 1$).

## References

* Wolfgang Woess, *Some old and basic facts about random walks on groups*, arXiv:2209.00319
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Eventually-positive supermultiplicative Fekete lemma -/

namespace Filter

private lemma pow_mul_le_of_supermultiplicative {a : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n)
    (hsuper : ∀ m n, a m * a n ≤ a (m + n)) (q m r : ℕ) :
    a m ^ q * a r ≤ a (q * m + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.add_one_mul, add_right_comm, pow_succ', mul_assoc]
    have hmul : a m * (a m ^ q * a r) ≤ a m * a (q * m + r) :=
      mul_le_mul_of_nonneg_left ih (ha_nonneg m)
    exact hmul.trans (by rw [Nat.add_comm (q * m + r) m]; exact hsuper m (q * m + r))

/-- For a sequence `a : ℕ → ℝ` whose $n$-th roots are bounded above, every $a(m)^{1/m}$ with
`1 ≤ m` lies below `sSup ((fun n ↦ a n ^ (n : ℝ)⁻¹) '' Set.Ici 1)`. -/
theorem rpow_le_sSup_of_supermultiplicative {a : ℕ → ℝ}
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹))
    {m : ℕ} (hm : 1 ≤ m) :
    (a m) ^ (m : ℝ)⁻¹ ≤ sSup ((fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) '' Set.Ici 1) :=
  le_csSup (hbdd.mono (Set.image_subset_range _ _)) ⟨m, hm, rfl⟩

/-- **Lower `liminf` bound in the eventually-positive supermultiplicative Fekete lemma**: for a
nonnegative supermultiplicative sequence `a : ℕ → ℝ` with bounded-above $n$-th roots that is
eventually positive, `(a m) ^ (m : ℝ)⁻¹ ≤ Filter.atTop.liminf (fun n ↦ (a n) ^ (n : ℝ)⁻¹)` for
every `m ≥ 1`. -/
theorem rpow_le_liminf_of_supermultiplicative_of_eventually_pos {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹))
    (hsuper : ∀ m n, a m * a n ≤ a (m + n))
    (hevent : ∃ n₀, ∀ n ≥ n₀, 0 < a n)
    {m : ℕ} (hm : 1 ≤ m) :
    (a m) ^ (m : ℝ)⁻¹ ≤ Filter.atTop.liminf (fun n ↦ (a n) ^ (n : ℝ)⁻¹) := by
  have hbdd_atTop : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) :=
    Filter.isBoundedUnder_of (let ⟨C, hC⟩ := hbdd; ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩)
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) :=
    hbdd_atTop.isCobounded_flip
  by_cases ham0 : a m = 0
  · rw [ham0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
    exact Filter.le_liminf_of_le hcobdd
      (Eventually.of_forall fun n ↦ Real.rpow_nonneg (ha_nonneg n) _)
  · have ham_pos : 0 < a m := lt_of_le_of_ne (ha_nonneg m) (Ne.symm ham0)
    obtain ⟨n₀, hn₀⟩ := hevent
    let M : ℝ := (a m) ^ (m : ℝ)⁻¹
    have hM_pos : 0 < M := Real.rpow_pos_of_pos ham_pos _
    let I : Finset ℕ := Finset.Ico n₀ (n₀ + m)
    have hI_ne : I.Nonempty := Finset.nonempty_Ico.mpr (by omega)
    let δ : ℝ := I.inf' hI_ne (fun r ↦ M ^ (-(r : ℝ)) * a r)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      exact mul_pos (Real.rpow_pos_of_pos hM_pos _) (hn₀ r (Finset.mem_Ico.mp hr).1)
    have hlower : ∀ n ≥ max n₀ 1, M * δ ^ (n : ℝ)⁻¹ ≤ (a n) ^ (n : ℝ)⁻¹ := by
      intro n hn
      have hn₀_le : n₀ ≤ n := (le_max_left n₀ 1).trans hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right n₀ 1).trans hn)
      let q : ℕ := (n - n₀) / m
      let r : ℕ := n₀ + (n - n₀) % m
      have hr_mem : r ∈ I := Finset.mem_Ico.mpr
        ⟨Nat.le_add_right n₀ _, Nat.add_lt_add_left (Nat.mod_lt _ hm) n₀⟩
      have hqm_r : q * m + r = n := by
        have hdiv := Nat.div_add_mod (n - n₀) m
        calc q * m + r = m * ((n - n₀) / m) + (n - n₀) % m + n₀ := by
              dsimp only [q, r]; ring
          _ = (n - n₀) + n₀ := by rw [hdiv]
          _ = n := Nat.sub_add_cancel hn₀_le
      have hδ_le : δ ≤ M ^ (-(r : ℝ)) * a r := Finset.inf'_le _ hr_mem
      have hpow_eq : a m ^ q = M ^ (n : ℝ) * M ^ (-(r : ℝ)) := by
        have hM_m : M ^ (m : ℝ) = a m := by
          dsimp only [M]
          rw [← Real.rpow_mul (ha_nonneg m), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
            Real.rpow_one]
        have hqm_cast : (m : ℝ) * (q : ℝ) + (r : ℝ) = (n : ℝ) := by
          exact_mod_cast (by rw [Nat.mul_comm m q]; exact hqm_r)
        calc a m ^ q
            = (M ^ (m : ℝ)) ^ (q : ℝ) := by rw [hM_m, Real.rpow_natCast]
          _ = M ^ ((m : ℝ) * (q : ℝ)) := by rw [← Real.rpow_mul hM_pos.le]
          _ = M ^ ((n : ℝ) + (-(r : ℝ))) := by congr 1; linarith
          _ = M ^ (n : ℝ) * M ^ (-(r : ℝ)) := Real.rpow_add hM_pos _ _
      have hprod_le : M ^ (n : ℝ) * δ ≤ a n := by
        calc M ^ (n : ℝ) * δ
            ≤ M ^ (n : ℝ) * (M ^ (-(r : ℝ)) * a r) :=
              mul_le_mul_of_nonneg_left hδ_le (Real.rpow_nonneg hM_pos.le _)
          _ = a m ^ q * a r := by rw [← mul_assoc, ← hpow_eq]
          _ ≤ a (q * m + r) := pow_mul_le_of_supermultiplicative ha_nonneg hsuper q m r
          _ = a n := by rw [hqm_r]
      calc M * δ ^ (n : ℝ)⁻¹
          = (M ^ (n : ℝ)) ^ (n : ℝ)⁻¹ * δ ^ (n : ℝ)⁻¹ := by
            rw [← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
        _ = (M ^ (n : ℝ) * δ) ^ (n : ℝ)⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hδ_pos.le]
        _ ≤ (a n) ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hM_pos.le _) hδ_pos.le)
              hprod_le (inv_nonneg.mpr hn_pos.le)
    have hlim : Tendsto (fun n : ℕ ↦ M * δ ^ (n : ℝ)⁻¹) atTop (𝓝 M) := by
      simpa using tendsto_const_nhds.mul
        (((Real.continuous_const_rpow hδ_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
          tendsto_inv_atTop_nhds_zero_nat)
    refine le_of_forall_lt_imp_le_of_dense fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, ε ≤ (a n) ^ (n : ℝ)⁻¹ := by
      filter_upwards [(hlim.eventually (lt_mem_nhds hε)), eventually_ge_atTop (max n₀ 1)] with
        n hn1 hn2
      exact hn1.le.trans (hlower n hn2)
    exact Filter.le_liminf_of_le hcobdd hev

/-- **Eventually-positive supermultiplicative Fekete's lemma**: if `a : ℕ → ℝ` is nonnegative,
supermultiplicative (`a m * a n ≤ a (m + n)`), eventually positive, and has bounded-above $n$-th
roots, then `a n ^ (n : ℝ)⁻¹` converges to `sSup ((fun n ↦ a n ^ (n : ℝ)⁻¹) '' Set.Ici 1)`. -/
theorem tendsto_rpow_of_supermultiplicative_of_eventually_pos {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹))
    (hsuper : ∀ m n, a m * a n ≤ a (m + n))
    (hevent : ∃ n₀, ∀ n ≥ n₀, 0 < a n) :
    Tendsto (fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) '' Set.Ici 1))) := by
  let u : ℕ → ℝ := fun n ↦ (a n) ^ (n : ℝ)⁻¹
  let L : ℝ := sSup (u '' Set.Ici 1)
  have hu_bdd_above : Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of (let ⟨C, hC⟩ := hbdd; ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩)
  have hu_bdd_below : Filter.atTop.IsBoundedUnder (· ≥ ·) u :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ Real.rpow_nonneg (ha_nonneg n) _⟩
  have hL_le_liminf : L ≤ Filter.atTop.liminf u := by
    refine csSup_le ⟨u 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    exact rpow_le_liminf_of_supermultiplicative_of_eventually_pos ha_nonneg hbdd hsuper hevent hm
  have hlimsup_le_L : Filter.atTop.limsup u ≤ L := by
    refine Filter.limsup_le_of_le hu_bdd_below.isCobounded_flip ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact rpow_le_sSup_of_supermultiplicative hbdd hn
  exact tendsto_of_le_liminf_of_limsup_le hL_le_liminf hlimsup_le_L hu_bdd_above hu_bdd_below

end Filter

/-! ### 2. Spectral radius of a Markov kernel -/

namespace ProbabilityTheory.Kernel

section SpectralRadiusDef

variable {S : Type*} [MeasurableSpace S]

/-- The **spectral radius** of a transition kernel `κ : Kernel S S` at state `x : S`, defined as
`limsup_{n → ∞} ((κ ^ n) x {x}).toReal ^ (n : ℝ)⁻¹`. -/
noncomputable def spectralRadius (κ : Kernel S S) (x : S) : ℝ :=
  Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.spectralRadius`. -/
theorem spectralRadius_def (κ : Kernel S S) (x : S) :
    κ.spectralRadius x =
      Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) := rfl

/-- The identity kernel `Kernel.id` has spectral radius `1` at every state. -/
@[simp]
theorem spectralRadius_id (x : S) : (Kernel.id : Kernel S S).spectralRadius x = 1 := by
  rw [spectralRadius_def]
  have hconst : ∀ n : ℕ, (((Kernel.id ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹ = 1 := fun n ↦ by
    have hpow : (Kernel.id ^ n : Kernel S S) = Kernel.id := by
      induction n with
      | zero => rw [pow_zero, one_def]
      | succ n ih => rw [pow_add, pow_one, ih, id_comp]
    rw [hpow, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x),
      ENNReal.toReal_one, Real.one_rpow]
  simp_rw [hconst]
  exact Filter.limsup_const 1

end SpectralRadiusDef

section MarkovBounds

variable {S : Type*} [MeasurableSpace S]

private lemma pow_apply_singleton_rpow_nonneg (κ : Kernel S S) (x y : S) (n : ℕ) :
    0 ≤ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹ :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

private lemma isBoundedUnder_ge_pow_apply_singleton_rpow (κ : Kernel S S) (x y : S) :
    Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) :=
  Filter.isBoundedUnder_of ⟨0, fun n ↦ pow_apply_singleton_rpow_nonneg κ x y n⟩

variable {κ : Kernel S S} [IsMarkovKernel κ]

private lemma pow_apply_singleton_toReal_le_one (x y : S) (n : ℕ) :
    ((κ ^ n) x {y}).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : (κ ^ n) x {y} ≤ 1))

private lemma pow_apply_singleton_rpow_le_one (x y : S) (n : ℕ) :
    (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹ ≤ 1 :=
  Real.rpow_le_one ENNReal.toReal_nonneg (pow_apply_singleton_toReal_le_one x y n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma bddAbove_pow_apply_singleton_rpow (x y : S) :
    BddAbove (Set.range fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact pow_apply_singleton_rpow_le_one x y n⟩

private lemma isBoundedUnder_le_pow_apply_singleton_rpow (x y : S) :
    Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ pow_apply_singleton_rpow_le_one x y n⟩

private lemma pow_apply_singleton_mul_self_le (x : S) (m j : ℕ) :
    (((κ ^ m) x {x}).toReal) ^ j ≤ ((κ ^ (j * m)) x {x}).toReal := by
  induction j with
  | zero =>
    simp [one_def, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x)]
  | succ j ih =>
    rw [pow_succ, Nat.add_one_mul]
    have hmul : (((κ ^ m) x {x}).toReal) ^ j * ((κ ^ m) x {x}).toReal ≤
        ((κ ^ (j * m)) x {x}).toReal * ((κ ^ m) x {x}).toReal :=
      mul_le_mul_of_nonneg_right ih ENNReal.toReal_nonneg
    have hck : ((κ ^ (j * m)) x {x}).toReal * ((κ ^ m) x {x}).toReal ≤
        ((κ ^ (j * m + m)) x {x}).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (pow_apply_singleton_mul_le_pow_add_apply κ (j * m) m x x)
    exact hmul.trans hck

/-- The spectral radius of any Markov kernel is nonnegative. -/
theorem spectralRadius_nonneg (x : S) : 0 ≤ κ.spectralRadius x := by
  rw [spectralRadius_def]
  exact Filter.le_limsup_of_frequently_le
    (Frequently.of_forall fun n : ℕ ↦ pow_apply_singleton_rpow_nonneg κ x x n)
    (isBoundedUnder_le_pow_apply_singleton_rpow x x)

/-- The spectral radius of any Markov kernel is at most `1`. -/
theorem spectralRadius_le_one (x : S) : κ.spectralRadius x ≤ 1 := by
  rw [spectralRadius_def]
  exact Filter.limsup_le_of_le (isBoundedUnder_ge_pow_apply_singleton_rpow κ x x).isCobounded_flip
    (Eventually.of_forall fun n ↦ pow_apply_singleton_rpow_le_one x x n)

end MarkovBounds

section IrreducibleSpectralRadiusNoSingleton

variable {S : Type*} [MeasurableSpace S]
  {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

private lemma tendsto_nat_div_add_const (a b : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((a + n + b : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((a + b : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hsub : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + ((a + b : ℕ) : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using hadd.inv₀ (by norm_num)
  refine hsub.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : ((a + n + b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  field_simp [hn_pos, hm_pos]
  ring

private lemma limsup_pow_apply_singleton_rpow_le (x y z w : S) :
    Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) ≤
      Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) z {w}).toReal) ^ (n : ℝ)⁻¹) := by
  let f : S → S → ℕ → ℝ := fun u v n ↦ (((κ ^ n) u {v}).toReal) ^ (n : ℝ)⁻¹
  let R : ℝ := Filter.atTop.limsup (f x y)
  have hR_nonneg : 0 ≤ R :=
    Filter.le_limsup_of_frequently_le
      (Frequently.of_forall fun n : ℕ ↦ pow_apply_singleton_rpow_nonneg κ x y n)
      (isBoundedUnder_le_pow_apply_singleton_rpow x y)
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hRpos
  · change R ≤ Filter.atTop.limsup (f z w)
    rw [← hR0]
    exact Filter.le_limsup_of_frequently_le
      (Frequently.of_forall fun n : ℕ ↦ pow_apply_singleton_rpow_nonneg κ z w n)
      (isBoundedUnder_le_pow_apply_singleton_rpow z w)
  · obtain ⟨a, ha⟩ := exists_pos_pow_apply_singleton (κ := κ) z x
    obtain ⟨b, hb⟩ := exists_pos_pow_apply_singleton (κ := κ) y w
    let p : ℝ := ((κ ^ a) z {x}).toReal
    let q : ℝ := ((κ ^ b) y {w}).toReal
    have hp_pos : 0 < p := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
    have hq_pos : 0 < q := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
    have hpq_pos : 0 < p * q := mul_pos hp_pos hq_pos
    refine le_of_forall_lt_imp_le_of_dense fun r' hr' ↦ ?_
    obtain ⟨r, hr_low, hr_high⟩ := exists_between (max_lt hRpos hr')
    have hr_pos : 0 < r := (le_max_left 0 r').trans_lt hr_low
    have hr'_lt_r : r' < r := (le_max_right 0 r').trans_lt hr_low
    have hfreq_r : ∃ᶠ n : ℕ in atTop, r < f x y n :=
      Filter.frequently_lt_of_lt_limsup
        (isBoundedUnder_ge_pow_apply_singleton_rpow κ x y).isCobounded_flip hr_high
    have hshift_top : Tendsto (fun n : ℕ ↦ a + n + b) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ a + n + b by omega) tendsto_id
    have hpq_tend : Tendsto (fun n : ℕ ↦ (p * q) ^ ((a + n + b : ℕ) : ℝ)⁻¹) atTop (𝓝 1) :=
      ((Real.continuous_const_rpow hpq_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        (tendsto_inv_atTop_nhds_zero_nat.comp hshift_top)
    have hr_tend : Tendsto (fun n : ℕ ↦ r ^ ((n : ℝ) / ((a + n + b : ℕ) : ℝ))) atTop (𝓝 r) :=
      ((Real.continuous_const_rpow hr_pos.ne').tendsto' 1 r (Real.rpow_one _)).comp
        (tendsto_nat_div_add_const a b)
    have hprod_tend : Tendsto
        (fun n : ℕ ↦ (p * q) ^ ((a + n + b : ℕ) : ℝ)⁻¹ * r ^ ((n : ℝ) / ((a + n + b : ℕ) : ℝ)))
        atTop (𝓝 r) := by
      simpa only [one_mul] using hpq_tend.mul hr_tend
    have hev_prod : ∀ᶠ n : ℕ in atTop,
        r' < (p * q) ^ ((a + n + b : ℕ) : ℝ)⁻¹ * r ^ ((n : ℝ) / ((a + n + b : ℕ) : ℝ)) :=
      hprod_tend.eventually (lt_mem_nhds hr'_lt_r)
    have hcomb : ∃ᶠ n : ℕ in atTop,
        r < f x y n ∧
          r' < (p * q) ^ ((a + n + b : ℕ) : ℝ)⁻¹ * r ^ ((n : ℝ) / ((a + n + b : ℕ) : ℝ)) ∧
          1 ≤ n :=
      hfreq_r.and_eventually (hev_prod.and (eventually_ge_atTop 1))
    have hfreq_m : ∃ᶠ m : ℕ in atTop, r' ≤ f z w m := by
      rw [Filter.frequently_atTop] at hcomb ⊢
      intro N
      obtain ⟨n, hnN, hfn, hprod, hn1⟩ := hcomb N
      refine ⟨a + n + b, by omega, ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hm_pos : (0 : ℝ) < (a + n + b : ℕ) := Nat.cast_pos.mpr (by omega)
      have hpow_lt : r ^ n < ((κ ^ n) x {y}).toReal := by
        calc r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
          _ < (f x y n) ^ (n : ℝ) := Real.rpow_lt_rpow hr_pos.le hfn hn_pos
          _ = ((κ ^ n) x {y}).toReal := by
              dsimp only [f]
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hn_pos.ne',
                Real.rpow_one]
      have hck : (p * q) * ((κ ^ n) x {y}).toReal ≤ ((κ ^ (a + n + b)) z {w}).toReal := by
        have he1 : (κ ^ a) z {x} * (κ ^ n) x {y} * (κ ^ b) y {w} ≤ (κ ^ (a + n + b)) z {w} :=
          (mul_le_mul_left (pow_apply_singleton_mul_le_pow_add_apply κ a n z x) _).trans
            (pow_apply_singleton_mul_le_pow_add_apply κ (a + n) b z y)
        have he2 : ((κ ^ a) z {x} * (κ ^ b) y {w}) * (κ ^ n) x {y} ≤ (κ ^ (a + n + b)) z {w} :=
          by simpa only [mul_assoc, mul_comm ((κ ^ n) x {y}) ((κ ^ b) y {w})] using he1
        simpa only [p, q, ENNReal.toReal_mul] using
          ENNReal.toReal_mono (measure_ne_top _ _) he2
      have hmid : (p * q) * r ^ n ≤ ((κ ^ (a + n + b)) z {w}).toReal :=
        (mul_le_mul_of_nonneg_left hpow_lt.le hpq_pos.le).trans hck
      have hrew : (p * q) ^ ((a + n + b : ℕ) : ℝ)⁻¹ * r ^ ((n : ℝ) / ((a + n + b : ℕ) : ℝ)) =
          ((p * q) * r ^ n) ^ ((a + n + b : ℕ) : ℝ)⁻¹ := by
        rw [Real.mul_rpow hpq_pos.le (pow_nonneg hr_pos.le n), ← Real.rpow_natCast r n,
          ← Real.rpow_mul hr_pos.le, div_eq_mul_inv]
      refine hprod.le.trans ?_
      rw [hrew]
      exact Real.rpow_le_rpow (mul_nonneg hpq_pos.le (pow_nonneg hr_pos.le n)) hmid
        (inv_nonneg.mpr hm_pos.le)
    exact Filter.le_limsup_of_frequently_le hfreq_m
      (isBoundedUnder_le_pow_apply_singleton_rpow z w)

/-- For an irreducible Markov kernel, the spectral radius is independent of the base state. -/
theorem spectralRadius_eq (x y : S) : κ.spectralRadius x = κ.spectralRadius y := by
  rw [spectralRadius_def, spectralRadius_def]
  exact le_antisymm (limsup_pow_apply_singleton_rpow_le x x y y)
    (limsup_pow_apply_singleton_rpow_le y y x x)

/-- For an irreducible Markov kernel, `limsup_{n → ∞} ((κ ^ n) x {y}).toReal ^ (n : ℝ)⁻¹` equals
`κ.spectralRadius x` for all `x, y : S`. -/
theorem limsup_pow_apply_singleton_rpow_eq_spectralRadius (x y : S) :
    Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) =
      κ.spectralRadius x := by
  rw [spectralRadius_def]
  exact le_antisymm (limsup_pow_apply_singleton_rpow_le x y x x)
    (limsup_pow_apply_singleton_rpow_le x x x y)

private lemma aperiodic_self_tendsto_sSup (hκ : κ.IsAperiodic) (x : S) :
    Tendsto (fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (sSup ((fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) '' Set.Ici 1))) ∧
      sSup ((fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) '' Set.Ici 1) =
        κ.spectralRadius x := by
  let a : ℕ → ℝ := fun n ↦ ((κ ^ n) x {x}).toReal
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ ↦ ENNReal.toReal_nonneg
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) :=
    bddAbove_pow_apply_singleton_rpow x x
  have hsuper : ∀ m n, a m * a n ≤ a (m + n) := fun m n ↦ by
    dsimp only [a]
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (pow_apply_singleton_mul_le_pow_add_apply κ m n x x)
  have hevent : ∃ n₀, ∀ n ≥ n₀, 0 < a n := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hκ.eventually_pos_pow_apply_singleton x x)
    exact ⟨n₀, fun n hn ↦ ENNReal.toReal_pos (hn₀ n hn).ne' (measure_ne_top _ _)⟩
  have hlim := Filter.tendsto_rpow_of_supermultiplicative_of_eventually_pos
    ha_nonneg hbdd hsuper hevent
  have hsup_eq : sSup ((fun n : ℕ ↦ (a n) ^ (n : ℝ)⁻¹) '' Set.Ici 1) = κ.spectralRadius x := by
    rw [spectralRadius_def]
    exact hlim.limsup_eq.symm
  exact ⟨hlim, hsup_eq⟩

end IrreducibleSpectralRadiusNoSingleton

section IrreducibleSpectralRadius

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

private lemma exists_pos_step_pos_pow_self (x : S) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < (κ ^ m) x {x} := by
  have hcount : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hsum : ∑' y : S, κ x {y} = 1 := by
    simpa using Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
  have hex : ∃ y : S, 0 < κ x {y} := by
    by_contra hzero
    push Not at hzero
    have hall0 : ∀ y : S, κ x {y} = 0 := fun y ↦ nonpos_iff_eq_zero.mp (hzero y)
    simp [hall0] at hsum
  obtain ⟨y, hy⟩ := hex
  obtain ⟨k, hk⟩ := exists_pos_pow_apply_singleton (κ := κ) y x
  refine ⟨1 + k, by omega, ?_⟩
  rw [← pow_one κ] at hy
  exact pow_add_apply_pos hy hk

/-- Every state of an irreducible Markov kernel has strictly positive spectral radius. -/
theorem spectralRadius_pos (x : S) : 0 < κ.spectralRadius x := by
  obtain ⟨m, hm1, hm_pos⟩ := exists_pos_step_pos_pow_self (κ := κ) x
  let c : ℝ := ((κ ^ m) x {x}).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hm_pos.ne' (measure_ne_top _ _)
  have hroot_pos : 0 < c ^ (m : ℝ)⁻¹ := Real.rpow_pos_of_pos hc_pos _
  have hfreq : ∃ᶠ n : ℕ in atTop, c ^ (m : ℝ)⁻¹ ≤ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹ := by
    rw [Filter.frequently_atTop]
    intro N
    let j : ℕ := max N 1
    refine ⟨j * m, Nat.le_trans (le_max_left N 1) (Nat.le_mul_of_pos_right j hm1), ?_⟩
    have hj1 : 1 ≤ j := le_max_right N 1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hj_m_pos : (0 : ℝ) < (j * m : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hj1 hm1)
    calc c ^ (m : ℝ)⁻¹
        = (c ^ (j : ℝ)) ^ (((j : ℝ) * (m : ℝ))⁻¹) := by
          rw [← Real.rpow_mul hc_pos.le]
          congr 1
          field_simp [hj_pos.ne']
      _ = (c ^ j) ^ ((j * m : ℕ) : ℝ)⁻¹ := by rw [Real.rpow_natCast, Nat.cast_mul]
      _ ≤ (((κ ^ (j * m)) x {x}).toReal) ^ ((j * m : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hc_pos.le j) (pow_apply_singleton_mul_self_le x m j)
            (inv_nonneg.mpr hj_m_pos.le)
  rw [spectralRadius_def]
  exact lt_of_lt_of_le hroot_pos (Filter.le_limsup_of_frequently_le hfreq
    (isBoundedUnder_le_pow_apply_singleton_rpow x x))

/-- **Aperiodic Fekete convergence**: for an irreducible aperiodic Markov kernel,
`((κ ^ n) x {y}).toReal ^ (n : ℝ)⁻¹` converges to `κ.spectralRadius x` for all `x, y : S`. -/
theorem IsAperiodic.tendsto_pow_apply_singleton_rpow (hκ : κ.IsAperiodic) (x y : S) :
    Tendsto (fun n : ℕ ↦ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹) atTop (𝓝 (κ.spectralRadius x)) := by
  have hlim_xx : Tendsto (fun n : ℕ ↦ (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (κ.spectralRadius x)) := by
    obtain ⟨h1, h2⟩ := aperiodic_self_tendsto_sSup hκ x
    rwa [h2] at h1
  have hρ_pos : 0 < κ.spectralRadius x := spectralRadius_pos x
  obtain ⟨a, ha⟩ := exists_pos_pow_apply_singleton (κ := κ) x y
  obtain ⟨b, hb⟩ := exists_pos_pow_apply_singleton (κ := κ) y x
  let p : ℝ := ((κ ^ a) x {y}).toReal
  let q : ℝ := ((κ ^ b) y {x}).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hq_pos : 0 < q := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
  let lo : ℕ → ℝ := fun n ↦
    ((((κ ^ (n - a)) x {x}).toReal) ^ ((n - a : ℕ) : ℝ)⁻¹) ^ (((n - a : ℕ) : ℝ) / (n : ℝ)) *
      p ^ (n : ℝ)⁻¹
  let hi : ℕ → ℝ := fun n ↦
    ((((κ ^ (n + b)) x {x}).toReal) ^ ((n + b : ℕ) : ℝ)⁻¹) ^ (((n + b : ℕ) : ℝ) / (n : ℝ)) *
      q⁻¹ ^ (n : ℝ)⁻¹
  have hsub_top : Tendsto (fun n : ℕ ↦ n - a) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + a, fun n hn ↦ by omega⟩
  have hdiv_lo : Tendsto (fun n : ℕ ↦ ((n - a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (a : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hsub.congr' ((eventually_ge_atTop (max a 1)).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [Nat.cast_sub ((le_max_left a 1).trans hn)]; field_simp [hn_ne]
  have hdiv_hi : Tendsto (fun n : ℕ ↦ ((n + b : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (b : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hadd.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [Nat.cast_add]; field_simp [hn_ne]
  have hrpow_tend : ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop →
      Tendsto (fun n ↦ ((s n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) →
      Tendsto (fun n : ℕ ↦
        ((((κ ^ (s n)) x {x}).toReal) ^ ((s n : ℕ) : ℝ)⁻¹) ^ (((s n : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (κ.spectralRadius x)) := fun hs hdiv ↦ by
    simpa only [Function.comp_def, Real.rpow_one] using
      (Real.continuousAt_rpow (κ.spectralRadius x, 1) (Or.inl hρ_pos.ne')).tendsto.comp
        ((hlim_xx.comp hs).prodMk_nhds hdiv)
  have hrpow_const : ∀ {c : ℝ}, 0 < c → Tendsto (fun n : ℕ ↦ c ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
    fun hc ↦ ((Real.continuous_const_rpow hc.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat
  have hlo_tend : Tendsto lo atTop (𝓝 (κ.spectralRadius x)) := by
    simpa only [lo, mul_one] using
      (hrpow_tend hsub_top hdiv_lo).mul (hrpow_const hp_pos)
  have hhi_tend : Tendsto hi atTop (𝓝 (κ.spectralRadius x)) := by
    simpa only [hi, mul_one] using
      (hrpow_tend (tendsto_add_atTop_nat b) hdiv_hi).mul (hrpow_const (inv_pos.mpr hq_pos))
  have hev_lo : ∀ᶠ n : ℕ in atTop, lo n ≤ (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (a + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hna_pos : (0 : ℝ) < (n - a : ℕ) := Nat.cast_pos.mpr (by omega)
    have hck : ((κ ^ (n - a)) x {x}).toReal * p ≤ ((κ ^ n) x {y}).toReal := by
      have hmul := pow_apply_singleton_mul_le_pow_add_apply κ (n - a) a x x (s := {y})
      rw [Nat.sub_add_cancel (by omega)] at hmul
      simpa only [p, ENNReal.toReal_mul] using ENNReal.toReal_mono (measure_ne_top _ _) hmul
    have hlo_eq : lo n = (((κ ^ (n - a)) x {x}).toReal * p) ^ (n : ℝ)⁻¹ := by
      dsimp only [lo]
      rw [Real.mul_rpow ENNReal.toReal_nonneg hp_pos.le, ← Real.rpow_mul ENNReal.toReal_nonneg]
      congr 2; field_simp [hna_pos.ne']
    rw [hlo_eq]
    exact Real.rpow_le_rpow (mul_nonneg ENNReal.toReal_nonneg hp_pos.le) hck
      (inv_nonneg.mpr hn_pos.le)
  have hev_hi : ∀ᶠ n : ℕ in atTop, (((κ ^ n) x {y}).toReal) ^ (n : ℝ)⁻¹ ≤ hi n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnb_pos : (0 : ℝ) < (n + b : ℕ) := Nat.cast_pos.mpr (by omega)
    have hck : ((κ ^ n) x {y}).toReal ≤ ((κ ^ (n + b)) x {x}).toReal * q⁻¹ := by
      have hmul : ((κ ^ n) x {y}).toReal * q ≤ ((κ ^ (n + b)) x {x}).toReal := by
        simpa only [q, ENNReal.toReal_mul] using ENNReal.toReal_mono (measure_ne_top _ _)
          (pow_apply_singleton_mul_le_pow_add_apply κ n b x y (s := {x}))
      exact (le_mul_inv_iff₀ hq_pos).mpr hmul
    have hhi_eq : hi n = (((κ ^ (n + b)) x {x}).toReal * q⁻¹) ^ (n : ℝ)⁻¹ := by
      dsimp only [hi]
      rw [Real.mul_rpow ENNReal.toReal_nonneg (inv_nonneg.mpr hq_pos.le),
        ← Real.rpow_mul ENNReal.toReal_nonneg]
      congr 2; field_simp [hnb_pos.ne']
    rw [hhi_eq]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hck (inv_nonneg.mpr hn_pos.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend hev_lo hev_hi

/-- Under irreducibility and aperiodicity, every diagonal $n$-th root `((κ ^ n) x {x}).toReal ^ n⁻¹`
for `n ≥ 1` is bounded above by `κ.spectralRadius x`. -/
theorem IsAperiodic.rpow_pow_apply_singleton_self_le_spectralRadius (hκ : κ.IsAperiodic)
    {x : S} {n : ℕ} (hn : 1 ≤ n) :
    (((κ ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹ ≤ κ.spectralRadius x := by
  obtain ⟨hlim1, _⟩ := aperiodic_self_tendsto_sSup hκ x
  have hlim2 := hκ.tendsto_pow_apply_singleton_rpow x x
  have heq : sSup ((fun k : ℕ ↦ (((κ ^ k) x {x}).toReal) ^ (k : ℝ)⁻¹) '' Set.Ici 1) =
      κ.spectralRadius x := tendsto_nhds_unique hlim1 hlim2
  rw [← heq]
  exact Filter.rpow_le_sSup_of_supermultiplicative (bddAbove_pow_apply_singleton_rpow x x) hn

/-- Under irreducibility and aperiodicity, `((κ ^ n) x {x}).toReal ≤ (κ.spectralRadius x) ^ n`
for all `n : ℕ`. -/
theorem IsAperiodic.pow_apply_singleton_self_le_spectralRadius_pow (hκ : κ.IsAperiodic)
    (x : S) (n : ℕ) : ((κ ^ n) x {x}).toReal ≤ (κ.spectralRadius x) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [one_def, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x)]
  · have hrpow := hκ.rpow_pow_apply_singleton_self_le_spectralRadius (x := x) hn
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hrpow
      (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one, Real.rpow_natCast] at hpow

end IrreducibleSpectralRadius

/-! ### 3. Pruitt–Vere-Jones positive `ρ`-subharmonic function -/

section SubharmonicExistence

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]

private noncomputable def greenSeries (κ : Kernel S S) (x₀ : S) (r : ℝ) (x : S) : ℝ :=
  ∑' n : ℕ, ((κ ^ n) x {x₀}).toReal * r ^ n

private lemma summable_greenSeries (x₀ : S) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_lt : r < 1 / κ.spectralRadius x₀) (x : S) :
    Summable fun n : ℕ ↦ ((κ ^ n) x {x₀}).toReal * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hρ_pos : 0 < κ.spectralRadius x₀ := spectralRadius_pos x₀
    have hrρ : r * κ.spectralRadius x₀ < 1 := (lt_div_iff₀ hρ_pos).mp hr_lt
    let q : ℝ := (r * κ.spectralRadius x₀ + 1) / 2
    have hq0 : 0 < q := by dsimp [q]; positivity
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hρ_lt_qdiv : κ.spectralRadius x₀ < q / r := by
      rw [lt_div_iff₀ hr_pos]; dsimp [q]; linarith
    have hlimsup : Filter.atTop.limsup (fun n : ℕ ↦ (((κ ^ n) x {x₀}).toReal) ^ (n : ℝ)⁻¹) <
        q / r := by
      rw [limsup_pow_apply_singleton_rpow_eq_spectralRadius x x₀, spectralRadius_eq x x₀]
      exact hρ_lt_qdiv
    have hev := Filter.eventually_lt_of_limsup_lt hlimsup
      (isBoundedUnder_le_pow_apply_singleton_rpow x x₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr_pos.le _))
      (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).comp_injective (add_left_injective N))
    obtain ⟨hk_lt, hk1⟩ := hN (k + N) (Nat.le_add_left N k)
    have hpow_lt : ((κ ^ (k + N)) x {x₀}).toReal < (q / r) ^ (k + N) := by
      have hpos : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr hk1
      calc ((κ ^ (k + N)) x {x₀}).toReal
          = ((((κ ^ (k + N)) x {x₀}).toReal) ^ ((k + N : ℕ) : ℝ)⁻¹) ^ ((k + N : ℕ) : ℝ) := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hpos.ne', Real.rpow_one]
        _ < (q / r) ^ ((k + N : ℕ) : ℝ) :=
            Real.rpow_lt_rpow (pow_apply_singleton_rpow_nonneg κ x x₀ (k + N)) hk_lt hpos
        _ = (q / r) ^ (k + N) := Real.rpow_natCast _ _
    have hmul_le : ((κ ^ (k + N)) x {x₀}).toReal * r ^ (k + N) ≤
        (q / r) ^ (k + N) * r ^ (k + N) :=
      mul_le_mul_of_nonneg_right hpow_lt.le (pow_nonneg hr_pos.le _)
    have hqr_eq : (q / r) ^ (k + N) * r ^ (k + N) = q ^ (k + N) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
    exact hmul_le.trans_eq hqr_eq

private lemma ofReal_greenSeries (x₀ : S) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_hi : r < 1 / κ.spectralRadius x₀) (z : S) :
    ENNReal.ofReal (greenSeries κ x₀ r z) =
      ∑' n : ℕ, (κ ^ n) z {x₀} * ENNReal.ofReal (r ^ n) := by
  have hz := summable_greenSeries (κ := κ) x₀ hr0 hr_hi z
  dsimp only [greenSeries]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr0 n)) hz]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma one_le_greenSeries_self (x₀ : S) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_lt : r < 1 / κ.spectralRadius x₀) : 1 ≤ greenSeries κ x₀ r x₀ := by
  have hsum := summable_greenSeries (κ := κ) x₀ hr0 hr_lt x₀
  have h0 : ((κ ^ 0) x₀ {x₀}).toReal * r ^ 0 ≤ greenSeries κ x₀ r x₀ :=
    hsum.le_tsum 0 fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr0 _)
  simpa [one_def, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x₀)] using h0

private lemma greenSeries_bounds (x₀ x : S) :
    ∃ c M : ℝ, 0 < c ∧ ∀ {r : ℝ}, 1 / (2 * κ.spectralRadius x₀) ≤ r →
      r < 1 / κ.spectralRadius x₀ →
      greenSeries κ x₀ r x / greenSeries κ x₀ r x₀ ∈ Set.Icc c M := by
  have hρ_pos : 0 < κ.spectralRadius x₀ := spectralRadius_pos x₀
  have hlo_pos : 0 < 1 / (2 * κ.spectralRadius x₀) := by positivity
  obtain ⟨b, hb⟩ := exists_pos_pow_apply_singleton (κ := κ) x x₀
  obtain ⟨a, ha⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ x
  let c : ℝ := ((κ ^ b) x {x₀}).toReal * (1 / (2 * κ.spectralRadius x₀)) ^ b
  let ca : ℝ := ((κ ^ a) x₀ {x}).toReal * (1 / (2 * κ.spectralRadius x₀)) ^ a
  have hc_pos : 0 < c :=
    mul_pos (ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)) (pow_pos hlo_pos b)
  have hca_pos : 0 < ca :=
    mul_pos (ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)) (pow_pos hlo_pos a)
  refine ⟨c, ca⁻¹, hc_pos, fun {r} hr_lo hr_hi ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hr_lo
  have hG0_pos : 0 < greenSeries κ x₀ r x₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_greenSeries_self (κ := κ) x₀ hr_pos.le hr_hi)
  have hck_sum : ∀ {u v : S} (k : ℕ),
      ((κ ^ k) v {u}).toReal * r ^ k * greenSeries κ x₀ r u ≤ greenSeries κ x₀ r v := by
    intro u v k
    have henn : (κ ^ k) v {u} * ENNReal.ofReal (r ^ k) * ENNReal.ofReal (greenSeries κ x₀ r u) ≤
        ENNReal.ofReal (greenSeries κ x₀ r v) := by
      rw [ofReal_greenSeries (κ := κ) x₀ hr_pos.le hr_hi u,
        ofReal_greenSeries (κ := κ) x₀ hr_pos.le hr_hi v, ← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum fun n ↦ ?_).trans
        (tsum_comp_le_tsum_of_injective (f := fun n ↦ k + n) (add_right_injective k)
          (fun n ↦ (κ ^ n) v {x₀} * ENNReal.ofReal (r ^ n)))
      calc (κ ^ k) v {u} * ENNReal.ofReal (r ^ k) * ((κ ^ n) u {x₀} * ENNReal.ofReal (r ^ n))
          = ((κ ^ k) v {u} * (κ ^ n) u {x₀}) *
              (ENNReal.ofReal (r ^ k) * ENNReal.ofReal (r ^ n)) := by ring
        _ ≤ (κ ^ (k + n)) v {x₀} * ENNReal.ofReal (r ^ (k + n)) := by
              rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le k), ← _root_.pow_add]
              exact mul_le_mul_left (pow_apply_singleton_mul_le_pow_add_apply κ k n v u) _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    have hGu_nonneg : 0 ≤ greenSeries κ x₀ r u :=
      tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr_pos.le n)
    have hGv_nonneg : 0 ≤ greenSeries κ x₀ r v :=
      tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr_pos.le n)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le k),
      ENNReal.toReal_ofReal hGu_nonneg, ENNReal.toReal_ofReal hGv_nonneg] using hto
  constructor
  · have hstep : c * greenSeries κ x₀ r x₀ ≤ greenSeries κ x₀ r x := by
      refine (mul_le_mul_of_nonneg_right ?_ hG0_pos.le).trans (hck_sum (u := x₀) (v := x) b)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_pos.le hr_lo b) ENNReal.toReal_nonneg
    exact (le_div_iff₀ hG0_pos).mpr hstep
  · have hstep : ca * greenSeries κ x₀ r x ≤ greenSeries κ x₀ r x₀ := by
      refine (mul_le_mul_of_nonneg_right ?_ ?_).trans (hck_sum (u := x) (v := x₀) a)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_pos.le hr_lo a) ENNReal.toReal_nonneg
      · exact tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr_pos.le n)
    rw [div_le_iff₀ hG0_pos]
    simpa only [mul_comm (greenSeries κ x₀ r x₀)] using (le_inv_mul_iff₀ hca_pos).mpr hstep

private lemma greenSeries_subharmonic_step (x₀ : S) {r : ℝ} (hr_pos : 0 < r)
    (hr_hi : r < 1 / κ.spectralRadius x₀) (x : S) :
    Summable (fun y : S ↦ (κ x {y}).toReal * (greenSeries κ x₀ r y / greenSeries κ x₀ r x₀)) ∧
      r * ∑' y : S, (κ x {y}).toReal * (greenSeries κ x₀ r y / greenSeries κ x₀ r x₀) ≤
        greenSeries κ x₀ r x / greenSeries κ x₀ r x₀ := by
  have hcount : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hG_nonneg : ∀ z : S, 0 ≤ greenSeries κ x₀ r z := fun z ↦
    tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hr_pos.le n)
  have hG0_pos : 0 < greenSeries κ x₀ r x₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_greenSeries_self (κ := κ) x₀ hr_pos.le hr_hi)
  have hstep : ∀ n : ℕ, (κ ^ (n + 1)) x {x₀} = ∑' y : S, κ x {y} * (κ ^ n) y {x₀} := fun n ↦ by
    rw [Nat.add_comm n 1, pow_add_apply_eq_lintegral κ 1 n x (measurableSet_singleton x₀),
      pow_one, lintegral_countable']
    exact tsum_congr fun y ↦ mul_comm _ _
  have hcomm :
      (∑' n : ℕ, (κ ^ (n + 1)) x {x₀} * ENNReal.ofReal (r ^ (n + 1))) =
        ∑' y : S, ENNReal.ofReal ((κ x {y}).toReal * (r * greenSeries κ x₀ r y)) := by
    calc (∑' n : ℕ, (κ ^ (n + 1)) x {x₀} * ENNReal.ofReal (r ^ (n + 1)))
        = ∑' n : ℕ, (∑' y : S, κ x {y} * (κ ^ n) y {x₀}) * ENNReal.ofReal (r ^ (n + 1)) := by
            refine tsum_congr fun n ↦ ?_; rw [hstep n]
      _ = ∑' n : ℕ, ∑' y : S, κ x {y} * ((κ ^ n) y {x₀} * ENNReal.ofReal (r ^ (n + 1))) := by
            refine tsum_congr fun n ↦ ?_
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun y ↦ mul_assoc _ _ _
      _ = ∑' y : S, ∑' n : ℕ, κ x {y} * ((κ ^ n) y {x₀} * ENNReal.ofReal (r ^ (n + 1))) :=
            tsum_comm
      _ = ∑' y : S,
            κ x {y} * (ENNReal.ofReal r * ∑' n : ℕ, (κ ^ n) y {x₀} * ENNReal.ofReal (r ^ n)) := by
            refine tsum_congr fun y ↦ ?_
            rw [ENNReal.tsum_mul_left]; congr 1; rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun n ↦ by
              rw [_root_.pow_succ', ENNReal.ofReal_mul hr_pos.le, mul_left_comm]
      _ = ∑' y : S, ENNReal.ofReal ((κ x {y}).toReal * (r * greenSeries κ x₀ r y)) := by
            refine tsum_congr fun y ↦ ?_
            rw [← ofReal_greenSeries (κ := κ) x₀ hr_pos.le hr_hi y, ← ENNReal.ofReal_mul hr_pos.le,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hle_enn :
      (∑' y : S, ENNReal.ofReal ((κ x {y}).toReal * (r * greenSeries κ x₀ r y))) ≤
        ENNReal.ofReal (greenSeries κ x₀ r x) := by
    rw [← hcomm, ofReal_greenSeries (κ := κ) x₀ hr_pos.le hr_hi x]
    exact tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun n ↦ (κ ^ n) x {x₀} * ENNReal.ofReal (r ^ n))
  have hsum_y : Summable fun y : S ↦ (κ x {y}).toReal * (r * greenSeries κ x₀ r y) := by
    have hne : (∑' y : S, ENNReal.ofReal ((κ x {y}).toReal * (r * greenSeries κ x₀ r y))) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_enn
    simpa only [ENNReal.toReal_ofReal
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hr_pos.le (hG_nonneg _)))] using
      ENNReal.summable_toReal hne
  have hsum_norm : Summable fun y : S ↦
      (κ x {y}).toReal * (greenSeries κ x₀ r y / greenSeries κ x₀ r x₀) := by
    have hscaled := hsum_y.mul_left (r * greenSeries κ x₀ r x₀)⁻¹
    refine hscaled.congr fun y ↦ ?_
    field_simp [hr_pos.ne', hG0_pos.ne']
  have hle_real :
      ∑' y : S, (κ x {y}).toReal * (r * greenSeries κ x₀ r y) ≤ greenSeries κ x₀ r x := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (hG_nonneg x)] at hto
    simpa only [ENNReal.toReal_ofReal
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hr_pos.le (hG_nonneg _)))] using hto
  have hrew : (∑' y : S, (κ x {y}).toReal * (r * greenSeries κ x₀ r y)) =
      r * greenSeries κ x₀ r x₀ *
        ∑' y : S, (κ x {y}).toReal * (greenSeries κ x₀ r y / greenSeries κ x₀ r x₀) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    field_simp [hG0_pos.ne']
  rw [hrew] at hle_real
  have hdiv := div_le_div_of_nonneg_right hle_real hG0_pos.le
  rw [mul_assoc, mul_comm (greenSeries κ x₀ r x₀), ← mul_assoc,
    mul_div_cancel_right₀ _ hG0_pos.ne'] at hdiv
  exact ⟨hsum_norm, hdiv⟩

/-- **Pruitt–Vere-Jones $\rho$-subharmonic existence theorem**: for every irreducible Markov kernel
`κ` on a measurable space with measurable singletons and any base state `x₀ : S`, there exists a
strictly positive function `h : S → ℝ` such that `y ↦ (κ x {y}).toReal * h y` is summable for
every `x : S` and `∑' y : S, (κ x {y}).toReal * h y ≤ κ.spectralRadius x₀ * h x` for all `x`. -/
theorem exists_pos_subharmonic_of_isIrreducible (x₀ : S) :
    ∃ h : S → ℝ,
      (∀ x, 0 < h x) ∧
      (∀ x, Summable (fun y : S ↦ (κ x {y}).toReal * h y)) ∧
      ∀ x, ∑' y : S, (κ x {y}).toReal * h y ≤ κ.spectralRadius x₀ * h x := by
  have hcount : Countable S := countable_of_isIrreducible_count (κ := κ)
  let ρ : ℝ := κ.spectralRadius x₀
  have hρ_pos : 0 < ρ := spectralRadius_pos x₀
  let r : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) / ρ
  have hr_lo : ∀ m : ℕ, 1 / (2 * ρ) ≤ r m := fun m ↦ by
    have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [r]
    rw [show 1 / (2 * ρ) = (1 / 2) / ρ by ring]
    exact div_le_div_of_nonneg_right (by linarith) hρ_pos.le
  have hr_hi : ∀ m : ℕ, r m < 1 / ρ := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    exact div_lt_div_of_pos_right (by linarith) hρ_pos
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ lt_of_lt_of_le (by positivity) (hr_lo m)
  let H : ℕ → S → ℝ := fun m x ↦ greenSeries κ x₀ (r m) x / greenSeries κ x₀ (r m) x₀
  choose c M hc_pos hbounds using fun x : S ↦ greenSeries_bounds (κ := κ) x₀ x
  let K : Set (S → ℝ) := Set.univ.pi (fun x ↦ Set.Icc (c x) (M x))
  have hK_compact : IsCompact K := isCompact_univ_pi fun x ↦ isCompact_Icc
  have hH_mem : ∀ m : ℕ, H m ∈ K := fun m x _ ↦ hbounds x (hr_lo m) (hr_hi m)
  obtain ⟨h, hh_mem, φ, hφ_mono, hφ_tend⟩ := hK_compact.isSeqCompact hH_mem
  have hr_tend : Tendsto r atTop (𝓝 (1 / ρ)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    exact h1.div_const ρ
  have hrφ_tend : Tendsto (fun k : ℕ ↦ r (φ k)) atTop (𝓝 (1 / ρ)) :=
    hr_tend.comp hφ_mono.tendsto_atTop
  have hh_pos : ∀ x : S, 0 < h x := fun x ↦
    lt_of_lt_of_le (hc_pos x) (hh_mem x (Set.mem_univ x)).1
  have hfin_bound : ∀ (x : S) (F : Finset S),
      ∑ y ∈ F, (κ x {y}).toReal * h y ≤ ρ * h x := by
    intro x F
    have hhx_tend : Tendsto (fun k : ℕ ↦ H (φ k) x) atTop (𝓝 (h x)) :=
      (tendsto_pi_nhds.mp hφ_tend) x
    have hsum_tend : Tendsto
        (fun k : ℕ ↦ r (φ k) * ∑ y ∈ F, (κ x {y}).toReal * H (φ k) y) atTop
        (𝓝 ((1 / ρ) * ∑ y ∈ F, (κ x {y}).toReal * h y)) :=
      hrφ_tend.mul (tendsto_finsetSum F fun y _ ↦
        tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hφ_tend) y))
    have hle_k : ∀ k : ℕ,
        r (φ k) * ∑ y ∈ F, (κ x {y}).toReal * H (φ k) y ≤ H (φ k) x := fun k ↦ by
      have hterm_nonneg : ∀ y : S, 0 ≤ (κ x {y}).toReal * H (φ k) y := fun y ↦
        mul_nonneg ENNReal.toReal_nonneg (lt_of_lt_of_le (hc_pos y)
          (hH_mem (φ k) y (Set.mem_univ y)).1).le
      obtain ⟨hsum_y, hsub_y⟩ :=
        greenSeries_subharmonic_step (κ := κ) x₀ (hr_pos (φ k)) (hr_hi (φ k)) x
      exact (mul_le_mul_of_nonneg_left
        (hsum_y.sum_le_tsum F (fun y _ ↦ hterm_nonneg y)) (hr_pos (φ k)).le).trans hsub_y
    have hlim_le : (1 / ρ) * ∑ y ∈ F, (κ x {y}).toReal * h y ≤ h x :=
      le_of_tendsto_of_tendsto hsum_tend hhx_tend (Eventually.of_forall hle_k)
    have hmul := mul_le_mul_of_nonneg_left hlim_le hρ_pos.le
    simpa only [← mul_assoc, mul_one_div_cancel hρ_pos.ne', one_mul] using hmul
  have hh_sum : ∀ x : S, Summable fun y : S ↦ (κ x {y}).toReal * h y := fun x ↦
    summable_of_sum_le (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hh_pos y).le) (hfin_bound x)
  have hh_sub : ∀ x : S, ∑' y : S, (κ x {y}).toReal * h y ≤ ρ * h x := fun x ↦
    Real.tsum_le_of_sum_le (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hh_pos y).le) (hfin_bound x)
  exact ⟨h, hh_pos, hh_sum, hh_sub⟩

end SubharmonicExistence

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma stdLazyKernel_cycleKernel_two_pow_apply_singleton (n : ℕ) (hn : 1 ≤ n)
    (x y : Fin 2) : ((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ n) x {y} = 1 / 2 := by
  let κ := (TauCeti.Probability.cycleKernel 2).stdLazyKernel
  have h1 : ∀ a b : Fin 2, κ a {b} = 1 / 2 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have hne : a + 1 ≠ a := by fin_cases a <;> decide
      rw [show κ a {a} = (TauCeti.Probability.cycleKernel 2).stdLazyKernel a {a} from rfl,
        stdLazyKernel_apply_singleton_self, TauCeti.Probability.cycleKernel_apply,
        Measure.dirac_apply' _ (measurableSet_singleton a)]
      simp [hne]
    · have heq : a + 1 = b := by fin_cases a <;> fin_cases b <;> simp_all
      rw [show κ a {b} = (TauCeti.Probability.cycleKernel 2).stdLazyKernel a {b} from rfl,
        stdLazyKernel_apply_singleton_of_ne _ hab, TauCeti.Probability.cycleKernel_apply,
        Measure.dirac_apply_of_mem (by simp [heq]), mul_one]
  induction n, hn using Nat.le_induction generalizing x y with
  | base => simpa only [pow_one] using h1 x y
  | succ k hk ih =>
    rw [Nat.add_comm k 1, pow_add_apply_eq_lintegral κ 1 k x (measurableSet_singleton y),
      pow_one, lintegral_countable']
    rw [tsum_fintype, Fin.sum_univ_two, ih 0 y, ih 1 y, h1 x 0, h1 x 1]
    simp only [one_div, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- Concrete `[Nontrivial]` spectral-radius-one witness: the standard lazy 2-cycle
`(TauCeti.Probability.cycleKernel 2).stdLazyKernel` on `Fin 2` has spectral radius `1` at every
state. -/
theorem spectralRadius_stdLazyKernel_cycleKernel_two (x : Fin 2) :
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel.spectralRadius x = 1 := by
  rw [spectralRadius_def]
  have hlim : Tendsto (fun n : ℕ ↦
      ((((TauCeti.Probability.cycleKernel 2).stdLazyKernel ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹)
      atTop (𝓝 1) := by
    have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n : ℝ)⁻¹)) atTop (𝓝 1) :=
      ((Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto' 0 1
        (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat
    refine hhalf.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [stdLazyKernel_cycleKernel_two_pow_apply_singleton n hn x x, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  exact hlim.limsup_eq

/-- Concrete `[Nontrivial]` witness with `IsIrreducible`, `IsAperiodic`, and `spectralRadius = 1`:
the standard lazy 2-cycle on `Fin 2`. -/
theorem exists_nontrivial_spectralRadius_one_witness :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (κ : Kernel S S) (_ : IsMarkovKernel κ),
      κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ ∀ x : S, κ.spectralRadius x = 1 :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    (TauCeti.Probability.cycleKernel 2).stdLazyKernel, inferInstance,
    inferInstance, isAperiodic_stdLazyKernel _, spectralRadius_stdLazyKernel_cycleKernel_two⟩

/-- Concrete `[Nontrivial]` spectral-radius `< 1` witness: the biased integer walk
`TauCeti.Probability.integerWalk (1 / 5)` on `ℤ` has spectral radius at most `4 / 5 < 1` at every
state. -/
theorem spectralRadius_integerWalk_one_fifth_lt_one (x : ℤ) :
    (TauCeti.Probability.integerWalk ⟨1 / 5, by constructor <;> norm_num⟩).spectralRadius x <
      1 := by
  let p : unitInterval := ⟨1 / 5, by constructor <;> norm_num⟩
  have hirred : (TauCeti.Probability.integerWalk p).IsIrreducible Measure.count :=
    (TauCeti.Probability.integerWalk_isIrreducible_iff p).mpr ⟨by norm_num [p], by norm_num [p]⟩
  rw [spectralRadius_eq x 0, spectralRadius_def]
  have hle : ∀ k : ℕ, ((TauCeti.Probability.integerWalk p ^ k) 0 {0}).toReal ≤ (4 / 5 : ℝ) ^ k := by
    intro k
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← two_mul, TauCeti.Probability.integerWalk_pow_even_apply_self p n 0]
      have hp_val : (p : ℝ) = 1 / 5 := rfl
      have h1p_val : 1 - (p : ℝ) = 4 / 5 := by norm_num [p]
      rw [hp_val, h1p_val, ENNReal.toReal_ofReal (by positivity)]
      have hchoose : ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
        exact_mod_cast calc (2 * n).choose n
            ≤ ∑ j ∈ Finset.range (2 * n + 1), (2 * n).choose j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
          _ = 4 ^ n := by rw [pow_mul]; norm_num
      calc ((2 * n).choose n : ℝ) * (1 / 5 : ℝ) ^ n * (4 / 5 : ℝ) ^ n
          ≤ (4 : ℝ) ^ n * (1 / 5 : ℝ) ^ n * (4 / 5 : ℝ) ^ n := by gcongr
        _ = (4 / 5 : ℝ) ^ (2 * n) := by rw [two_mul, _root_.pow_add, ← mul_pow]; norm_num
    · rw [TauCeti.Probability.integerWalk_pow_odd_apply_self p n 0, ENNReal.toReal_zero]
      positivity
  have hlimsup : Filter.atTop.limsup
      (fun k : ℕ ↦ (((TauCeti.Probability.integerWalk p ^ k) 0 {0}).toReal) ^ (k : ℝ)⁻¹) ≤
      (4 / 5 : ℝ) := by
    refine Filter.limsup_le_of_le
      (isBoundedUnder_ge_pow_apply_singleton_rpow _ 0 0).isCobounded_flip ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc (((TauCeti.Probability.integerWalk p ^ k) 0 {0}).toReal) ^ (k : ℝ)⁻¹
        ≤ ((4 / 5 : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (hle k) (inv_nonneg.mpr hk_pos.le)
      _ = 4 / 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
  exact lt_of_le_of_lt hlimsup (by norm_num)

/-- Concrete `[Nontrivial]` witness with `IsIrreducible` and `spectralRadius < 1`: the biased
nearest-neighbor walk `TauCeti.Probability.integerWalk (1 / 5)` on `ℤ`. -/
theorem exists_nontrivial_spectralRadius_lt_one_witness :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (κ : Kernel S S) (_ : IsMarkovKernel κ),
      κ.IsIrreducible Measure.count ∧ ∀ x : S, κ.spectralRadius x < 1 := by
  let p : unitInterval := ⟨1 / 5, by constructor <;> norm_num⟩
  have hirred : (TauCeti.Probability.integerWalk p).IsIrreducible Measure.count :=
    (TauCeti.Probability.integerWalk_isIrreducible_iff p).mpr ⟨by norm_num [p], by norm_num [p]⟩
  exact ⟨ℤ, inferInstance, inferInstance, inferInstance,
    TauCeti.Probability.integerWalk p, inferInstance, hirred,
    spectralRadius_integerWalk_one_fifth_lt_one⟩

end Witnesses

end ProbabilityTheory.Kernel
