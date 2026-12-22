module

public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.ArcEstimate
public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.FundamentalDomain
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
import TauCeti.NumberTheory.Modular.Orbits

/-!
# Rankin–Swinnerton-Dyer Zero-Locus Theorem for Level-One Eisenstein Series

Combining the explicit Rankin–Swinnerton-Dyer arc estimate (`ArcEstimate`) with the level-one
valence formula `TauCeti.ModularForm.valence_formula`, we determine the complete zero divisor
of `ModularForm.E hk` for every even weight $k \ge 4$:

1. Writing $k = 12 N + s$ with $s \in \{0, 4, 6, 8, 10, 14\}$
   (`ModularForm.eisensteinArcZeroCount` and `ModularForm.eisensteinResidualWeight`), the
   valence formula yields $12 M + 6 a + 4 b = k$ where $M$ is the sum of non-elliptic orbit
   orders, $a = \mathrm{ord}_i(E_k)$, and $b = \mathrm{ord}_\rho(E_k)$.
2. By intermediate value theorem sign changes on the $N$ subintervals
   $[\theta_{j_0 + j}, \theta_{j_0 + j + 1}] \subseteq [\pi/3, \pi/2]$, $E_k$ admits $N$
   distinct zeros on `ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}`.
3. Arithmetic comparison with $12 M + 6 a + 4 b = k$ forces $M = N$, exact elliptic orders
   $a = \mathbb{1}_{k \equiv 2 \pmod 4}$ and $b = k \bmod 3$, simplicity ($\mathrm{ord} = 1$)
   of every arc zero, and zero order everywhere else on $\mathbb{H}$, proving that all zeros
   of $E_k$ in `ModularGroup.stdFd` lie on `ModularGroup.stdFdArc` (and all zeros in
   `𝒟` lie on the unit circle).

## Main declarations

- `ModularForm.eisensteinArcZeroCount`, `ModularForm.eisensteinArcZeroCount_def`,
  `ModularForm.eisensteinResidualWeight`, `ModularForm.eisensteinResidualWeight_def`,
  `ModularForm.twelve_mul_eisensteinArcZeroCount_add_eisensteinResidualWeight`,
  `ModularForm.eisensteinResidualWeight_mem`: canonical decomposition $k = 12 N + s$ with
  $s \in \{0, 4, 6, 8, 10, 14\}$.
- `ModularForm.orderOfVanishingAt_E_I`, `ModularForm.orderOfVanishingAt_E_rho`,
  `ModularForm.orderOfVanishingAt_E_rhoFD`: exact vanishing orders of $E_k$ at $i$, $\rho$,
  and $\rho + 1$.
- `ModularForm.E_zero_mem_stdFdArc`, `ModularForm.E_zero_norm_eq_one_of_mem_fd`,
  `ModularForm.orderOfVanishingAt_E_eq_one_of_mem_stdFdArc_sdiff`,
  `ModularForm.exists_strictMono_eisenstein_arc_zeros`,
  `ModularForm.ncard_eisenstein_zeros_stdFdArc_sdiff`: complete Rankin–Swinnerton-Dyer theorem
  for all even $k \ge 4$.

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex EisensteinSeries Filter ModularForm ModularGroup Set UpperHalfPlane
open scoped MatrixGroups Modular Real

namespace ModularForm

/-! ### 1. Canonical Decomposition $k = 12 N + s$ ($s \in \{0, 4, 6, 8, 10, 14\}$) -/

/-- Number of non-elliptic simple zeros of $E_k$ on `ModularGroup.stdFdArc \ {I, rhoFD}`
for even $k \ge 4$: $\lfloor k/12 \rfloor - 1$ if $k \equiv 2 \pmod{12}$ and
$\lfloor k/12 \rfloor$ otherwise. -/
def eisensteinArcZeroCount (k : ℕ) : ℕ :=
  if k % 12 = 2 then k / 12 - 1 else k / 12

/-- Definitional unfolding of `ModularForm.eisensteinArcZeroCount`. -/
theorem eisensteinArcZeroCount_def (k : ℕ) :
    eisensteinArcZeroCount k = if k % 12 = 2 then k / 12 - 1 else k / 12 := by
  rw [eisensteinArcZeroCount]

/-- Residual weight $s = k - 12 N \in \{0, 4, 6, 8, 10, 14\}$ for even $k \ge 4$. -/
def eisensteinResidualWeight (k : ℕ) : ℕ :=
  k - 12 * eisensteinArcZeroCount k

/-- Definitional unfolding of `ModularForm.eisensteinResidualWeight`. -/
theorem eisensteinResidualWeight_def (k : ℕ) :
    eisensteinResidualWeight k = k - 12 * eisensteinArcZeroCount k := by
  rw [eisensteinResidualWeight]

/-- Exact weight decomposition $12\,N + s = k$ for every even $k \ge 4$. -/
theorem twelve_mul_eisensteinArcZeroCount_add_eisensteinResidualWeight {k : ℕ} (hk : 4 ≤ k) :
    12 * eisensteinArcZeroCount k + eisensteinResidualWeight k = k := by
  rw [eisensteinResidualWeight_def, eisensteinArcZeroCount_def]
  split_ifs with h <;> omega

/-- For every even $k \ge 4$, the residual weight satisfies
$s \in \{0, 4, 6, 8, 10, 14\}$. -/
theorem eisensteinResidualWeight_mem {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    eisensteinResidualWeight k ∈ ({0, 4, 6, 8, 10, 14} : Finset ℕ) := by
  rw [eisensteinResidualWeight_def, eisensteinArcZeroCount_def]
  rcases hk2 with ⟨m, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h <;> omega

/-- Equivalence $1 \le N \iff 12 \le k \land k \neq 14$ for even $k \ge 4$. -/
theorem one_le_eisensteinArcZeroCount_iff {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    1 ≤ eisensteinArcZeroCount k ↔ 12 ≤ k ∧ k ≠ 14 := by
  rw [eisensteinArcZeroCount_def]
  rcases hk2 with ⟨m, rfl⟩
  split_ifs with h <;> omega

/-- Equivalence $N = 0 \iff k \in \{4, 6, 8, 10, 14\}$ for even $k \ge 4$. -/
theorem eisensteinArcZeroCount_eq_zero_iff {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    eisensteinArcZeroCount k = 0 ↔ k ∈ ({4, 6, 8, 10, 14} : Finset ℕ) := by
  have h := one_le_eisensteinArcZeroCount_iff hk hk2
  rcases hk2 with ⟨m, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### 2. Valence Formula Arithmetic and IVT Arc Zeros -/

private lemma E_coe_ne_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (⇑(E hk) : ℍ → ℂ) ≠ 0 := by
  intro h
  exact EisensteinSeries.E_ne_zero hk hk2 (DFunLike.coe_injective h)

private lemma qExpansionOrderAtCusp_E_eq_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    TauCeti.qExpansionOrderAtCusp 1 (⇑(E hk)) = 0 := by
  rw [TauCeti.ModularForm.qExpansionOrderAtCusp_eq_zero_iff one_pos
    one_mem_strictPeriods_SL (E_coe_ne_zero hk hk2)]
  have h0 : cuspFunction 1 (⇑(E hk)) 0 = (qExpansion 1 (E hk)).coeff 0 := by
    simp [UpperHalfPlane.qExpansion_coeff]
  rw [h0, EisensteinSeries.E_qExpansion_coeff_zero hk hk2]
  exact one_ne_zero

private lemma valence_formula_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    12 * (∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
        TauCeti.ModularForm.orderOfVanishingOnOrbit (E hk) q.val) +
      6 * TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.I +
      4 * TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.ρ = (k : ℤ) := by
  have hval := TauCeti.ModularForm.valence_formula (E hk) (E_coe_ne_zero hk hk2)
  rw [qExpansionOrderAtCusp_E_eq_zero hk hk2, Int.cast_zero, add_zero] at hval
  have hmul := congrArg (· * (12 : ℂ)) hval
  have hlhs :
      ((∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
          TauCeti.ModularForm.orderOfVanishingOnOrbit (E hk) q.val : ℤ) : ℂ) * 12 +
        (1 / 2 * ((TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.I : ℤ) : ℂ)) * 12 +
        (1 / 3 * ((TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.ρ : ℤ) : ℂ)) * 12 =
        ((12 * (∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
          TauCeti.ModularForm.orderOfVanishingOnOrbit (E hk) q.val) +
          6 * TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.I +
          4 * TauCeti.orderOfVanishingAt (⇑(E hk)) UpperHalfPlane.ρ : ℤ) : ℂ) := by
    push_cast
    ring
  have hrhs : ((k : ℤ) : ℂ) / 12 * 12 = ((k : ℤ) : ℂ) := by
    push_cast
    ring
  rw [add_mul, add_mul, hlhs, hrhs] at hmul
  exact Int.cast_injective (α := ℂ) hmul

private lemma elliptic_lower_bounds_E {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    ((if k % 4 = 2 then 1 else 0 : ℕ) : ℤ) ≤
        TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I ∧
      ((k % 3 : ℕ) : ℤ) ≤
        TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ ∧
      12 * (∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
          TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val) +
        6 * (TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I -
          ((if k % 4 = 2 then 1 else 0 : ℕ) : ℤ)) +
        4 * (TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ -
          ((k % 3 : ℕ) : ℤ)) =
        12 * (eisensteinArcZeroCount k : ℤ) := by
  have hval := valence_formula_E (by omega : 3 ≤ k) hk2
  have ha0 : 0 ≤ TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I :=
    TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo _) _
  have hb0 : 0 ≤ TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ :=
    TauCeti.orderOfVanishingAt_nonneg (ModularFormClass.holo _) _
  have hres := twelve_mul_eisensteinArcZeroCount_add_eisensteinResidualWeight hk
  have hs := eisensteinResidualWeight_mem hk hk2
  have ha_ge : ((if k % 4 = 2 then 1 else 0 : ℕ) : ℤ) ≤
      TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I := by
    split_ifs with hk4
    · have ha_odd : ¬ (2 : ℤ) ∣ TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k)))
          UpperHalfPlane.I := by
        intro ⟨t, ht⟩
        omega
      omega
    · exact ha0
  have hb_ge : ((k % 3 : ℕ) : ℤ) ≤
      TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ := by
    omega
  refine ⟨ha_ge, hb_ge, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  split_ifs <;> omega

private lemma exists_arc_zero_in_Ioo {k : ℕ} (hk : 12 ≤ k) (hk2 : Even k)
    {j₀ : ℕ} (hl : Real.pi / 3 ≤ 2 * Real.pi * (j₀ : ℝ) / (k : ℝ))
    (hr : 2 * Real.pi * ((j₀ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.pi / 2) :
    ∃ θ ∈ Set.Ioo (2 * Real.pi * (j₀ : ℝ) / (k : ℝ))
        (2 * Real.pi * ((j₀ + 1 : ℕ) : ℝ) / (k : ℝ)),
      eisensteinArcReal (by omega : 3 ≤ k) θ = 0 := by
  let a : ℝ := 2 * Real.pi * (j₀ : ℝ) / (k : ℝ)
  let b : ℝ := 2 * Real.pi * ((j₀ + 1 : ℕ) : ℝ) / (k : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hab : a ≤ b := by
    dsimp [a, b]
    have hj : (j₀ : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j₀
    gcongr
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 Real.pi := by
    intro θ hθ
    exact ⟨lt_of_lt_of_le (by positivity) (hl.trans hθ.1),
      lt_of_le_of_lt (hθ.2.trans hr) (by linarith [Real.pi_pos])⟩
  have hcont : ContinuousOn (eisensteinArcReal (by omega : 3 ≤ k)) (Set.Icc a b) :=
    (continuousOn_eisensteinArcReal (by omega)).mono hsub
  have ha_mem : a ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) := ⟨hl, hab.trans hr⟩
  have hb_mem : b ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) := ⟨hl.trans hab, hr⟩
  have hzeros : ∃ θ ∈ Set.Icc a b, eisensteinArcReal (by omega : 3 ≤ k) θ = 0 := by
    rcases Nat.even_or_odd j₀ with hj | hj
    · have hfa : 0 < eisensteinArcReal (by omega : 3 ≤ k) a :=
        eisensteinArcReal_two_pi_mul_div_pos hk hk2 hj ha_mem
      have hfb : eisensteinArcReal (by omega : 3 ≤ k) b < 0 :=
        eisensteinArcReal_two_pi_mul_div_neg hk hk2 hj.add_one hb_mem
      exact intermediate_value_Icc' hab hcont ⟨hfb.le, hfa.le⟩
    · have hfa : eisensteinArcReal (by omega : 3 ≤ k) a < 0 :=
        eisensteinArcReal_two_pi_mul_div_neg hk hk2 hj ha_mem
      have hfb : 0 < eisensteinArcReal (by omega : 3 ≤ k) b :=
        eisensteinArcReal_two_pi_mul_div_pos hk hk2 hj.add_one hb_mem
      exact intermediate_value_Icc hab hcont ⟨hfa.le, hfb.le⟩
  obtain ⟨θ, hθIcc, hθ0⟩ := hzeros
  have ha_ne : eisensteinArcReal (by omega : 3 ≤ k) a ≠ 0 := by
    rcases Nat.even_or_odd j₀ with hj | hj
    · exact (eisensteinArcReal_two_pi_mul_div_pos hk hk2 hj ha_mem).ne'
    · exact (eisensteinArcReal_two_pi_mul_div_neg hk hk2 hj ha_mem).ne
  have hb_ne : eisensteinArcReal (by omega : 3 ≤ k) b ≠ 0 := by
    rcases Nat.even_or_odd j₀ with hj | hj
    · exact (eisensteinArcReal_two_pi_mul_div_neg hk hk2 hj.add_one hb_mem).ne
    · exact (eisensteinArcReal_two_pi_mul_div_pos hk hk2 hj.add_one hb_mem).ne'
  refine ⟨θ, ⟨lt_of_le_of_ne hθIcc.1 ?_, lt_of_le_of_ne hθIcc.2 ?_⟩, hθ0⟩
  · intro h
    exact ha_ne (by simpa [a, h] using hθ0)
  · intro h
    exact hb_ne (by simpa [b, h] using hθ0)

private lemma mem_stdFdArc_sdiff_of_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    (⟨Complex.exp (Complex.I * (θ : ℂ)),
      im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) hθ.1.le,
        lt_of_le_of_lt hθ.2.le (by linarith [Real.pi_pos])⟩⟩ : ℍ) ∈
      ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} := by
  let z : ℍ := ⟨Complex.exp (Complex.I * (θ : ℂ)),
    im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) hθ.1.le,
      lt_of_le_of_lt hθ.2.le (by linarith [Real.pi_pos])⟩⟩
  have hnorm : ‖(z : ℂ)‖ = 1 := by
    simp [z, mul_comm Complex.I (θ : ℂ)]
  have hre : z.re = Real.cos θ := by
    change (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hre_pos : 0 < z.re := by
    rw [hre]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hre_lt : z.re < 1 / 2 := by
    rw [hre, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 3).trans hθ.1.le,
        by linarith [Real.pi_pos, hθ.2]⟩ hθ.1
  refine ⟨ModularGroup.mem_stdFdArc_iff.mpr ⟨hnorm, hre_pos.le, hre_lt.le⟩, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun hI ↦ ?_, fun hρ ↦ ?_⟩
  · have hre0 : z.re = 0 := by simpa [z] using congrArg UpperHalfPlane.re hI
    linarith
  · have hre1 : z.re = 1 / 2 := by simpa [z] using congrArg UpperHalfPlane.re hρ
    linarith

private lemma finsum_nonneg_sub_range_eq_zero {α : Type*} {N : ℕ} {f : α → ℤ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_supp : f.HasFiniteSupport)
    {g : Fin N → α} (hg_inj : Function.Injective g) (hg_pos : ∀ j, 1 ≤ f (g j))
    (hsum : ∑ᶠ x, f x ≤ (N : ℤ)) :
    (∑ᶠ x, f x = (N : ℤ)) ∧ (∀ j, f (g j) = 1) ∧ (∀ x ∉ Set.range g, f x = 0) := by
  classical
  let Sg : Finset α := Finset.univ.image g
  let S : Finset α := hf_supp.toFinset ∪ Sg
  have hfinsum : ∑ᶠ x, f x = ∑ x ∈ S, f x :=
    finsum_eq_sum_of_support_subset f (fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hf_supp.mem_toFinset.mpr hx)))
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ Sg, f x) + ∑ x ∈ S \ Sg, f x := by
    rw [add_comm, Finset.sum_sdiff Finset.subset_union_right]
  have hSg : ∑ x ∈ Sg, f x = ∑ j : Fin N, f (g j) :=
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ hg_inj h)
  have hge : (N : ℤ) ≤ ∑ j : Fin N, f (g j) := by
    calc
      (N : ℤ) = ∑ _j : Fin N, (1 : ℤ) := by simp
      _ ≤ ∑ j : Fin N, f (g j) := Finset.sum_le_sum fun j _ ↦ hg_pos j
  have htail_nonneg : 0 ≤ ∑ x ∈ S \ Sg, f x :=
    Finset.sum_nonneg fun x _ ↦ hf_nonneg x
  rw [hfinsum, hsplit, hSg] at hsum
  have heq : ∑ᶠ x, f x = (N : ℤ) := by linarith
  have hfg_sum : ∑ j : Fin N, (f (g j) - 1) = 0 := by
    have h1 : ∑ j : Fin N, f (g j) = (N : ℤ) := by linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, h1, sub_self]
  have hj1 : ∀ j, f (g j) = 1 := by
    intro j
    have hle : f (g j) - 1 ≤ ∑ j' : Fin N, (f (g j') - 1) :=
      Finset.single_le_sum (f := fun j' : Fin N ↦ f (g j') - 1)
        (fun j' _ ↦ sub_nonneg.mpr (hg_pos j')) (Finset.mem_univ j)
    linarith [hg_pos j]
  have htail0 : ∑ x ∈ S \ Sg, f x = 0 := by linarith
  refine ⟨heq, hj1, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ S
  · have hx_sdiff : x ∈ S \ Sg := Finset.mem_sdiff.mpr ⟨hmem, fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      exact hx ⟨j, rfl⟩⟩
    have hle : f x ≤ ∑ y ∈ S \ Sg, f y :=
      Finset.single_le_sum (fun y _ ↦ hf_nonneg y) hx_sdiff
    linarith [hf_nonneg x]
  · by_contra hne
    exact hmem (Finset.mem_union_left _ (hf_supp.mem_toFinset.mpr hne))

private lemma nonEllipticOrbit_components_of_mem_stdFdArc_sdiff {z : ℍ}
    (hz : z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}) :
    (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.I ∧
      (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.ρ := by
  have hzFd : z ∈ ModularGroup.stdFd := ModularGroup.stdFdArc_subset_stdFd hz.1
  have hzD : z ∈ 𝒟 := ModularGroup.stdFd_subset_fd hzFd
  refine ⟨fun hq ↦ hz.2 (Or.inl ((TauCeti.ModularGroup.orbit_mk_eq_I_iff hzD).mp hq)),
    fun hq ↦ ?_⟩
  rcases (TauCeti.ModularGroup.orbit_mk_eq_ρ_iff hzD).mp hq with hρ | hρ'
  · exact ModularGroup.rho_notMem_stdFd (hρ ▸ hzFd)
  · exact hz.2 (Or.inr (hρ'.trans UpperHalfPlane.rhoFD_def.symm))

private lemma eisenstein_valence_summary {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    ∃ θ : Fin (eisensteinArcZeroCount k) → ℝ,
      StrictMono θ ∧
      (∀ j, θ j ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) ∧
      (∀ j,
        2 * Real.pi * ((2 * eisensteinArcZeroCount k + (eisensteinResidualWeight k + 1) / 4 +
            j.val : ℕ) : ℝ) / (k : ℝ) < θ j ∧
          θ j < 2 * Real.pi * ((2 * eisensteinArcZeroCount k +
            (eisensteinResidualWeight k + 1) / 4 + j.val + 1 : ℕ) : ℝ) / (k : ℝ)) ∧
      (∀ z, z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
          E (by omega : 3 ≤ k) z = 0 ↔
        ∃ j, (z : ℂ) = Complex.exp (Complex.I * (θ j : ℂ))) ∧
      TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I =
        (if k % 4 = 2 then 1 else 0 : ℕ) ∧
      TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ = (k % 3 : ℕ) ∧
      (∀ z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD},
        E (by omega : 3 ≤ k) z = 0 →
        TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) z = 1) ∧
      (∀ z ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) z = 0 → z ∈ ModularGroup.stdFdArc) := by
  let N : ℕ := eisensteinArcZeroCount k
  let s : ℕ := eisensteinResidualWeight k
  have hk_decomp := twelve_mul_eisensteinArcZeroCount_add_eisensteinResidualWeight hk
  have hs_mem := eisensteinResidualWeight_mem hk hk2
  have hval := elliptic_lower_bounds_E hk hk2
  have hM_nonneg : 0 ≤ ∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
      TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val :=
    finsum_nonneg fun q ↦ TauCeti.ModularForm.orderOfVanishingOnOrbit_nonneg _ _
  have hstd_arc_of_M_eq_N :
      (∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
        TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val = N) →
      (TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I =
          (if k % 4 = 2 then 1 else 0 : ℕ) ∧
        TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ = (k % 3 : ℕ)) := by
    intro hMN
    omega
  by_cases hN0 : N = 0
  · have hM0 : ∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
        TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val = 0 := by
      have hN0' : (eisensteinArcZeroCount k : ℤ) = 0 := by exact_mod_cast hN0
      omega
    have hEll := hstd_arc_of_M_eq_N (by simpa [N, hN0] using hM0)
    have hno_nonell : ∀ z ∈ ModularGroup.stdFd,
        z ≠ UpperHalfPlane.I → z ≠ UpperHalfPlane.rhoFD → E (by omega : 3 ≤ k) z ≠ 0 := by
      intro z hzFd hneI hneρFD hz0
      have hzD : z ∈ 𝒟 := ModularGroup.stdFd_subset_fd hzFd
      have hneI' : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
          Quotient.mk'' UpperHalfPlane.I := fun hq ↦
        hneI ((TauCeti.ModularGroup.orbit_mk_eq_I_iff hzD).mp hq)
      have hneρ' : (Quotient.mk'' z : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
          Quotient.mk'' UpperHalfPlane.ρ := by
        intro hq
        rcases (TauCeti.ModularGroup.orbit_mk_eq_ρ_iff hzD).mp hq with hρ | hρ'
        · exact ModularGroup.rho_notMem_stdFd (hρ ▸ hzFd)
        · exact hneρFD (hρ'.trans UpperHalfPlane.rhoFD_def.symm)
      let q : TauCeti.ModularForm.NonEllipticOrbit := ⟨Quotient.mk'' z, hneI', hneρ'⟩
      have hq_pos :
          0 < TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val := by
        rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
        exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
          (E_coe_ne_zero (by omega) hk2)).mpr hz0
      have hq_le : TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val ≤
          ∑ᶠ q' : TauCeti.ModularForm.NonEllipticOrbit,
            TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q'.val := by
        have hsupp :=
          TauCeti.ModularForm.hasFiniteSupport_orderOfVanishingOnOrbit_nonElliptic
            (E (by omega : 3 ≤ k))
        rw [finsum_eq_sum_of_support_subset _ fun x hx ↦ hsupp.mem_toFinset.mpr hx]
        exact Finset.single_le_sum
          (fun q' _ ↦ TauCeti.ModularForm.orderOfVanishingOnOrbit_nonneg _ _)
          (hsupp.mem_toFinset.mpr hq_pos.ne')
      linarith
    refine ⟨fun j ↦ absurd j.isLt (by omega), fun j ↦ absurd j.isLt (by omega),
      fun j ↦ absurd j.isLt (by omega), fun j ↦ absurd j.isLt (by omega), ?_,
      hEll.1, hEll.2, ?_, ?_⟩
    · intro z
      constructor
      · rintro ⟨⟨hzArc, hzSdiff⟩, hz0⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzSdiff
        exact absurd hz0 (hno_nonell z (ModularGroup.stdFdArc_subset_stdFd hzArc)
          hzSdiff.1 hzSdiff.2)
      · rintro ⟨j, _⟩
        exact absurd j.isLt (by omega)
    · intro z hz hz0
      exact absurd hz0 (hno_nonell z (ModularGroup.stdFdArc_subset_stdFd hz.1)
        (fun h ↦ hz.2 (Or.inl h)) (fun h ↦ hz.2 (Or.inr h)))
    · intro z hzFd hz0
      by_cases hI : z = UpperHalfPlane.I
      · exact hI ▸ ModularGroup.I_mem_stdFdArc
      by_cases hρ : z = UpperHalfPlane.rhoFD
      · exact hρ ▸ ModularGroup.rhoFD_mem_stdFdArc
      exact absurd hz0 (hno_nonell z hzFd hI hρ)
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hk12 : 12 ≤ k := by omega
    let j₀ : ℕ := 2 * N + (s + 1) / 4
    have hbounds : ∀ j : Fin N, 6 * (j₀ + j.val) ≥ k ∧ 4 * (j₀ + j.val + 1) ≤ k := by
      intro j
      have hj := j.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with hs | hs | hs | hs | hs | hs <;> dsimp [j₀] <;> omega
    have hstep : ∀ j : Fin N, ∃ θ ∈ Set.Ioo (2 * Real.pi * ((j₀ + j.val : ℕ) : ℝ) / (k : ℝ))
        (2 * Real.pi * ((j₀ + j.val + 1 : ℕ) : ℝ) / (k : ℝ)),
        eisensteinArcReal (by omega : 3 ≤ k) θ = 0 := by
      intro j
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hl : Real.pi / 3 ≤ 2 * Real.pi * ((j₀ + j.val : ℕ) : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hkpos]
        have h6 : (k : ℝ) ≤ 6 * ((j₀ + j.val : ℕ) : ℝ) := by exact_mod_cast (hbounds j).1
        nlinarith [Real.pi_pos]
      have hr : 2 * Real.pi * ((j₀ + j.val + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]
        have h4 : 4 * ((j₀ + j.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hbounds j).2
        nlinarith [Real.pi_pos]
      exact exists_arc_zero_in_Ioo hk12 hk2 hl hr
    choose θ hθ_mem hθ_zero using hstep
    have hθ_Ioo : ∀ j : Fin N, θ j ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
      intro j
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hl : Real.pi / 3 ≤ 2 * Real.pi * ((j₀ + j.val : ℕ) : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hkpos]
        have h6 : (k : ℝ) ≤ 6 * ((j₀ + j.val : ℕ) : ℝ) := by exact_mod_cast (hbounds j).1
        nlinarith [Real.pi_pos]
      have hr : 2 * Real.pi * ((j₀ + j.val + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]
        have h4 : 4 * ((j₀ + j.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hbounds j).2
        nlinarith [Real.pi_pos]
      exact ⟨lt_of_le_of_lt hl (hθ_mem j).1, lt_of_lt_of_le (hθ_mem j).2 hr⟩
    have hθ_strict : StrictMono θ := by
      intro j₁ j₂ hj
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hle : ((j₀ + j₁.val + 1 : ℕ) : ℝ) ≤ ((j₀ + j₂.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j₀ + j₁.val + 1 ≤ j₀ + j₂.val)
      have hmid :
          2 * Real.pi * ((j₀ + j₁.val + 1 : ℕ) : ℝ) / (k : ℝ) ≤
            2 * Real.pi * ((j₀ + j₂.val : ℕ) : ℝ) / (k : ℝ) := by
        gcongr
      exact (hθ_mem j₁).2.trans_le hmid |>.trans (hθ_mem j₂).1
    let z : Fin N → ℍ := fun j ↦
      ⟨Complex.exp (Complex.I * (θ j : ℂ)),
        im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) (hθ_Ioo j).1.le,
          lt_of_le_of_lt (hθ_Ioo j).2.le (by linarith [Real.pi_pos])⟩⟩
    have hz_mem : ∀ j,
        z j ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} :=
      fun j ↦ mem_stdFdArc_sdiff_of_Ioo (hθ_Ioo j)
    have hz_E : ∀ j, E (by omega : 3 ≤ k) (z j) = 0 := fun j ↦
      (eisensteinArcReal_eq_zero_iff (by omega)
        ⟨lt_of_lt_of_le (by positivity) (hθ_Ioo j).1.le,
          lt_of_le_of_lt (hθ_Ioo j).2.le (by linarith [Real.pi_pos])⟩).mp (hθ_zero j)
    have hz_inj : Function.Injective z := by
      intro j₁ j₂ hzj
      have hre : Real.cos (θ j₁) = Real.cos (θ j₂) := by
        have hcoe := congrArg (fun w : ℍ ↦ (w : ℂ).re) hzj
        change (Complex.exp (Complex.I * (θ j₁ : ℂ))).re =
          (Complex.exp (Complex.I * (θ j₂ : ℂ))).re at hcoe
        simpa only [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using hcoe
      have hIcc₁ : θ j₁ ∈ Set.Icc 0 Real.pi :=
        ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 3).trans (hθ_Ioo j₁).1.le,
          (hθ_Ioo j₁).2.le.trans (by linarith [Real.pi_pos])⟩
      have hIcc₂ : θ j₂ ∈ Set.Icc 0 Real.pi :=
        ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 3).trans (hθ_Ioo j₂).1.le,
          (hθ_Ioo j₂).2.le.trans (by linarith [Real.pi_pos])⟩
      exact hθ_strict.injective (Real.strictAntiOn_cos.injOn hIcc₁ hIcc₂ hre)
    let qOrb : Fin N → TauCeti.ModularForm.NonEllipticOrbit := fun j ↦
      ⟨Quotient.mk'' (z j),
        (nonEllipticOrbit_components_of_mem_stdFdArc_sdiff (hz_mem j)).1,
        (nonEllipticOrbit_components_of_mem_stdFdArc_sdiff (hz_mem j)).2⟩
    have hqOrb_inj : Function.Injective qOrb := by
      intro j₁ j₂ hq
      have hmk : (Quotient.mk'' (z j₁) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' (z j₂) := congrArg Subtype.val hq
      exact hz_inj (ModularGroup.orbit_mk_injOn_stdFd
        (ModularGroup.stdFdArc_subset_stdFd (hz_mem j₁).1)
        (ModularGroup.stdFdArc_subset_stdFd (hz_mem j₂).1) hmk)
    have hqOrb_pos : ∀ j,
        1 ≤ TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) (qOrb j).val := by
      intro j
      rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
      exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
        (E_coe_ne_zero (by omega) hk2)).mpr (hz_E j)
    have hM_le : ∑ᶠ q : TauCeti.ModularForm.NonEllipticOrbit,
        TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) q.val ≤ (N : ℤ) := by
      omega
    obtain ⟨hM_eq, hord_j, hord_out⟩ := finsum_nonneg_sub_range_eq_zero
      (fun q ↦ TauCeti.ModularForm.orderOfVanishingOnOrbit_nonneg _ _)
      (TauCeti.ModularForm.hasFiniteSupport_orderOfVanishingOnOrbit_nonElliptic _)
      hqOrb_inj hqOrb_pos hM_le
    have hEll := hstd_arc_of_M_eq_N hM_eq
    have h_iff : ∀ w,
        w ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
            E (by omega : 3 ≤ k) w = 0 ↔
          ∃ j, (w : ℂ) = Complex.exp (Complex.I * (θ j : ℂ)) := by
      intro w
      constructor
      · rintro ⟨hw, hw0⟩
        let qw : TauCeti.ModularForm.NonEllipticOrbit :=
          ⟨Quotient.mk'' w,
            (nonEllipticOrbit_components_of_mem_stdFdArc_sdiff hw).1,
            (nonEllipticOrbit_components_of_mem_stdFdArc_sdiff hw).2⟩
        have hpos :
            0 < TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) qw.val := by
          rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
          exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
            (E_coe_ne_zero (by omega) hk2)).mpr hw0
        have hmem_range : qw ∈ Set.range qOrb := by
          by_contra hnot
          have h0 := hord_out qw hnot
          omega
        rcases hmem_range with ⟨j, hj⟩
        have hw_eq : w = z j := ModularGroup.orbit_mk_injOn_stdFd
          (ModularGroup.stdFdArc_subset_stdFd (hz_mem j).1)
          (ModularGroup.stdFdArc_subset_stdFd hw.1) (congrArg Subtype.val hj) |>.symm
        exact ⟨j, by rw [hw_eq]⟩
      · rintro ⟨j, hj⟩
        have hw_eq : w = z j := UpperHalfPlane.coe_injective hj
        exact hw_eq ▸ ⟨hz_mem j, hz_E j⟩
    refine ⟨θ, hθ_strict, hθ_Ioo, hθ_mem, h_iff, hEll.1, hEll.2, ?_, ?_⟩
    · intro w hw hw0
      obtain ⟨j, hj⟩ := (h_iff w).mp ⟨hw, hw0⟩
      have hw_eq : w = z j := UpperHalfPlane.coe_injective hj
      have hj1 := hord_j j
      rwa [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk, ← hw_eq] at hj1
    · intro w hwFd hw0
      by_cases hI : w = UpperHalfPlane.I
      · exact hI ▸ ModularGroup.I_mem_stdFdArc
      by_cases hρFD : w = UpperHalfPlane.rhoFD
      · exact hρFD ▸ ModularGroup.rhoFD_mem_stdFdArc
      have hwD : w ∈ 𝒟 := ModularGroup.stdFd_subset_fd hwFd
      have hneI : (Quotient.mk'' w : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
          Quotient.mk'' UpperHalfPlane.I := fun hq ↦
        hI ((TauCeti.ModularGroup.orbit_mk_eq_I_iff hwD).mp hq)
      have hneρ : (Quotient.mk'' w : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠
          Quotient.mk'' UpperHalfPlane.ρ := by
        intro hq
        rcases (TauCeti.ModularGroup.orbit_mk_eq_ρ_iff hwD).mp hq with hρ | hρ'
        · exact ModularGroup.rho_notMem_stdFd (hρ ▸ hwFd)
        · exact hρFD (hρ'.trans UpperHalfPlane.rhoFD_def.symm)
      let qw : TauCeti.ModularForm.NonEllipticOrbit := ⟨Quotient.mk'' w, hneI, hneρ⟩
      have hpos :
          0 < TauCeti.ModularForm.orderOfVanishingOnOrbit (E (by omega : 3 ≤ k)) qw.val := by
        rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
        exact (TauCeti.orderOfVanishingAt_pos_iff (ModularFormClass.holo _)
          (E_coe_ne_zero (by omega) hk2)).mpr hw0
      have hmem_range : qw ∈ Set.range qOrb := by
        by_contra hnot
        have h0 := hord_out qw hnot
        omega
      rcases hmem_range with ⟨j, hj⟩
      have hw_eq : w = z j := (ModularGroup.orbit_mk_injOn_stdFd
        (ModularGroup.stdFdArc_subset_stdFd (hz_mem j).1) hwFd (congrArg Subtype.val hj)).symm
      exact hw_eq ▸ (hz_mem j).1

/-! ### 3. Public Rankin–Swinnerton-Dyer Zero-Locus Theorems -/

/-- Exact vanishing order of $E_k$ at $i$ for every even $k \ge 4$:
$\mathrm{ord}_i(E_k) = 1$ if $k \equiv 2 \pmod 4$, and $0$ if $4 \mid k$. -/
theorem orderOfVanishingAt_E_I {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.I =
      if k % 4 = 2 then 1 else 0 := by
  obtain ⟨_, _, _, _, _, hI, _, _, _⟩ := eisenstein_valence_summary hk hk2
  simpa using hI

/-- Exact vanishing order of $E_k$ at $\rho$ for every even $k \ge 4$:
$\mathrm{ord}_\rho(E_k) = k \bmod 3$. -/
theorem orderOfVanishingAt_E_rho {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.ρ = (k % 3 : ℕ) := by
  obtain ⟨_, _, _, _, _, _, hρ, _, _⟩ := eisenstein_valence_summary hk hk2
  exact hρ

/-- Exact vanishing order of $E_k$ at $\rho + 1$ (`UpperHalfPlane.rhoFD`) for every even
$k \ge 4$: $\mathrm{ord}_{\rho+1}(E_k) = k \bmod 3$. -/
theorem orderOfVanishingAt_E_rhoFD {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) UpperHalfPlane.rhoFD = (k % 3 : ℕ) := by
  have hper : Function.Periodic (⇑(E (by omega : 3 ≤ k)) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL
  have hcoe : (UpperHalfPlane.rhoFD : ℂ) = (UpperHalfPlane.ρ : ℂ) + 1 := by
    rw [UpperHalfPlane.coe_rhoFD]
  rw [TauCeti.orderOfVanishingAt_eq_of_coe_eq_add hper hcoe]
  exact orderOfVanishingAt_E_rho hk hk2

/-- **Rankin–Swinnerton-Dyer arc localization**: every zero of $E_k$ ($k \ge 4$ even) inside the
strict fundamental domain `ModularGroup.stdFd` lies on `ModularGroup.stdFdArc`. -/
theorem E_zero_mem_stdFdArc {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) {z : ℍ}
    (hz : z ∈ ModularGroup.stdFd) (hE : E (by omega : 3 ≤ k) z = 0) :
    z ∈ ModularGroup.stdFdArc := by
  obtain ⟨_, _, _, _, _, _, _, _, harc⟩ := eisenstein_valence_summary hk hk2
  exact harc z hz hE

/-- Every zero of $E_k$ ($k \ge 4$ even) in the closed fundamental domain `𝒟` lies on the
unit circle $|z| = 1$. -/
theorem E_zero_norm_eq_one_of_mem_fd {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) {z : ℍ}
    (hz : z ∈ 𝒟) (hE : E (by omega : 3 ≤ k) z = 0) : ‖(z : ℂ)‖ = 1 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_stdFd z
  have hgE : E (by omega : 3 ≤ k) (g • z) = 0 := by
    have hinv : (⇑(E (by omega : 3 ≤ k)) ∣[(k : ℤ)] g) = ⇑(E (by omega : 3 ≤ k)) :=
      (E (by omega : 3 ≤ k)).slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g, rfl⟩
    have hslash : E (by omega : 3 ≤ k) (g • z) =
        ((g 1 0 : ℂ) * z + g 1 1) ^ (k : ℤ) * E (by omega : 3 ≤ k) z :=
      (slash_action_eq'_iff (k : ℤ) (⇑(E (by omega : 3 ≤ k))) g z).mp (congrFun hinv z)
    rw [hslash, hE, mul_zero]
  have hgzArc : g • z ∈ ModularGroup.stdFdArc := E_zero_mem_stdFdArc hk hk2 hg hgE
  have hnorm_gz : ‖((g • z : ℍ) : ℂ)‖ = 1 := (ModularGroup.mem_stdFdArc_iff.mp hgzArc).1
  rcases cases_of_mem_fd_smul_mem_fd hz (ModularGroup.stdFd_subset_fd hg) with
    h1 | ⟨hT, hre⟩ | ⟨hTinv, hre⟩ | ⟨_, hnorm⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hgz : g • z = z :=
      (smul_eq_smul_of_eq_or_eq_neg h1).trans (one_smul _ _)
    rwa [← hgz]
  · have h1 := UpperHalfPlane.norm_coe_vadd_of_re_eq (r := (1 : ℝ)) (p := z) (by linarith)
    rw [← modular_T_smul, ← smul_eq_smul_of_eq_or_eq_neg hT] at h1
    linarith [h1, hnorm_gz]
  · have hre_gz : (g • z).re = -(1 / 2) := by
      rw [smul_eq_smul_of_eq_or_eq_neg hTinv, re_T_inv_smul, hre]
      norm_num
    have hre_nonneg := (ModularGroup.mem_stdFdArc_iff.mp hgzArc).2.1
    linarith
  · exact hnorm
  · rw [← UpperHalfPlane.rhoFD_def]
    exact UpperHalfPlane.norm_rhoFD
  · rw [← UpperHalfPlane.rhoFD_def]
    exact UpperHalfPlane.norm_rhoFD
  · rw [← UpperHalfPlane.rhoFD_def]
    exact UpperHalfPlane.norm_rhoFD
  · exact norm_ρ
  · exact norm_ρ
  · exact norm_ρ

/-- Every zero of $E_k$ ($k \ge 4$ even) in
`ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}` is simple. -/
theorem orderOfVanishingAt_E_eq_one_of_mem_stdFdArc_sdiff {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k)
    {z : ℍ} (hz : z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD})
    (hE : E (by omega : 3 ≤ k) z = 0) :
    TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) z = 1 := by
  obtain ⟨_, _, _, _, _, _, _, hord, _⟩ := eisenstein_valence_summary hk hk2
  exact hord z hz hE

/-- Full Rankin–Swinnerton-Dyer arc-zero parametrization for every even $k \ge 4$:
$E_k$ has exactly `eisensteinArcZeroCount k` zeros in
`ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}`, given by strictly
increasing angles $\theta_j \in (\theta_{j_0 + j}, \theta_{j_0 + j + 1}) \subset (\pi/3, \pi/2)$,
and all of them are simple. -/
theorem exists_strictMono_eisenstein_arc_zeros {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    ∃ θ : Fin (eisensteinArcZeroCount k) → ℝ,
      StrictMono θ ∧
      (∀ j, θ j ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) ∧
      (∀ j,
        2 * Real.pi * ((2 * eisensteinArcZeroCount k + (eisensteinResidualWeight k + 1) / 4 +
            j.val : ℕ) : ℝ) / (k : ℝ) < θ j ∧
          θ j < 2 * Real.pi * ((2 * eisensteinArcZeroCount k +
            (eisensteinResidualWeight k + 1) / 4 + j.val + 1 : ℕ) : ℝ) / (k : ℝ)) ∧
      (∀ z, z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
          E (by omega : 3 ≤ k) z = 0 ↔
        ∃ j, (z : ℂ) = Complex.exp (Complex.I * (θ j : ℂ))) := by
  obtain ⟨θ, hst, hIoo, hmem, hiff, _, _, _, _⟩ := eisenstein_valence_summary hk hk2
  exact ⟨θ, hst, hIoo, hmem, hiff⟩

/-- Exact cardinality of `{z ∈ stdFdArc \ {I, rhoFD} | E_k(z) = 0}` is
`eisensteinArcZeroCount k` for every even $k \ge 4$. -/
theorem ncard_eisenstein_zeros_stdFdArc_sdiff {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    Set.ncard {z : ℍ | z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
      E (by omega : 3 ≤ k) z = 0} = eisensteinArcZeroCount k := by
  obtain ⟨θ, hst, hIoo, _, hiff⟩ := exists_strictMono_eisenstein_arc_zeros hk hk2
  let f : Fin (eisensteinArcZeroCount k) → ℍ := fun j ↦
    ⟨Complex.exp (Complex.I * (θ j : ℂ)),
      im_cexp_I_mul_pos ⟨lt_of_lt_of_le (by positivity) (hIoo j).1.le,
        lt_of_le_of_lt (hIoo j).2.le (by linarith [Real.pi_pos])⟩⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hj
    have hre : Real.cos (θ j₁) = Real.cos (θ j₂) := by
      have hcoe := congrArg (fun w : ℍ ↦ (w : ℂ).re) hj
      change (Complex.exp (Complex.I * (θ j₁ : ℂ))).re =
        (Complex.exp (Complex.I * (θ j₂ : ℂ))).re at hcoe
      simpa only [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using hcoe
    have hIcc₁ : θ j₁ ∈ Set.Icc 0 Real.pi :=
      ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 3).trans (hIoo j₁).1.le,
        (hIoo j₁).2.le.trans (by linarith [Real.pi_pos])⟩
    have hIcc₂ : θ j₂ ∈ Set.Icc 0 Real.pi :=
      ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 3).trans (hIoo j₂).1.le,
        (hIoo j₂).2.le.trans (by linarith [Real.pi_pos])⟩
    exact hst.injective (Real.strictAntiOn_cos.injOn hIcc₁ hIcc₂ hre)
  have hset : {z : ℍ | z ∈ ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD} ∧
      E (by omega : 3 ≤ k) z = 0} = Set.range f := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, hiff z]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, UpperHalfPlane.coe_injective hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

end ModularForm

end
