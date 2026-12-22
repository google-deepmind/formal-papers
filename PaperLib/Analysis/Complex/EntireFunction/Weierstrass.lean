module

public import PaperLib.Analysis.Complex.EntireFunction.Basic
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor

import PaperLib.Analysis.Complex.MittagLeffler
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Weierstrass Divisor Realization and Integer Interpolation

Building on `Complex.weierstrassFactor` from
`TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor`, this module develops the
global Weierstrass existence and interpolation theory for `Complex.EntireFunction`:

1. **Power deviation bound**: `Complex.norm_weierstrassFactor_pow_sub_one_le` on the disc
   $\|z\| \le 1/2$.
2. **Weierstrass existence theorem**: `Complex.EntireFunction.exists_orderAt_eq`, realizing any
   multiplicity function `m : ℂ → ℕ` with closed discrete support as the exact vanishing-order
   divisor of a nonzero entire function (without growth or convergence-exponent hypotheses),
   together with the prescribed simple-zero specialization
   `Complex.EntireFunction.exists_zeroSet_eq`.
3. **Entire and unit interpolation on $\mathbb{Z}$**: `Complex.EntireFunction.exists_int_eq` and
   `Complex.EntireFunction.exists_isUnit_int_eq`, constructing entire (and nowhere-vanishing
   entire) functions taking arbitrary prescribed complex (respectively nonzero complex) values at
   all integers $k \in \mathbb{Z}$.

## Main declarations

* `Complex.norm_weierstrassFactor_pow_sub_one_le`
* `Complex.EntireFunction.exists_orderAt_eq`, `Complex.EntireFunction.exists_zeroSet_eq`
* `Complex.EntireFunction.exists_int_eq`, `Complex.EntireFunction.exists_isUnit_int_eq`

## References

* Béchir Amri, *On the structure of the ring of integer-valued entire functions*,
  arXiv:2110.12872 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators

namespace Complex

section WeierstrassFactor

private theorem norm_pow_sub_one_le_two_mul {u : ℂ} {m : ℕ} (hum : (m : ℝ) * ‖u‖ ≤ 1) :
    ‖(1 + u) ^ m - 1‖ ≤ 2 * (m : ℝ) * ‖u‖ := by
  have h1 : ‖(1 + u) ^ m - 1‖ ≤ Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
      Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ ↦ u)
  have hnorm : ‖(((m : ℝ) * ‖u‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hum
  have h2 := Complex.norm_exp_sub_one_le (x := (((m : ℝ) * ‖u‖ : ℝ) : ℂ)) hnorm
  have hexp_eq : ‖_root_.Complex.exp (((m : ℝ) * ‖u‖ : ℝ) : ℂ) - 1‖ =
      Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
  rw [hexp_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  linarith

/-- Quantitative power deviation bound for Weierstrass elementary factors: when $\|z\| \le 1/2$ and
$4 m \|z\|^{p + 1} \le 1$, we have $\|E_p(z)^m - 1\| \le 8 m \|z\|^{p + 1}$. -/
theorem norm_weierstrassFactor_pow_sub_one_le {p m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (hm : 4 * (m : ℝ) * ‖z‖ ^ (p + 1) ≤ 1) :
    ‖weierstrassFactor p z ^ m - 1‖ ≤ 8 * (m : ℝ) * ‖z‖ ^ (p + 1) := by
  let u := weierstrassFactor p z - 1
  have hu : ‖u‖ ≤ 4 * ‖z‖ ^ (p + 1) :=
    (norm_weierstrassFactor_sub_one_le p (hz.trans (by norm_num))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hum : (m : ℝ) * ‖u‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)).trans (by linarith)
  have h2 := norm_pow_sub_one_le_two_mul hum
  rw [show (1 : ℂ) + u = weierstrassFactor p z by dsimp [u]; ring] at h2
  exact h2.trans (by
    have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * (m : ℝ))
    linarith)

end WeierstrassFactor

namespace EntireFunction

section WeierstrassTheorem

private theorem finite_inter_closedBall_of_isClosed_isDiscrete {S : Set ℂ}
    (hclosed : IsClosed S) (hdisc : IsDiscrete S) (R : ℝ) :
    (S ∩ closedBall (0 : ℂ) R).Finite := by
  have hclosed_pre : IsClosed (((↑) : ↥(univ : Set ℂ) → ℂ) ⁻¹' S) :=
    hclosed.preimage continuous_subtypeVal
  exact ((isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite isOpen_univ
    (subset_univ S)).mp ⟨hclosed_pre, hdisc⟩) (closedBall 0 R) (subset_univ _)
    (isCompact_closedBall 0 R)

private theorem exists_genus_bound (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ p : ℕ, 8 * (m : ℝ) * (1 / 2 : ℝ) ^ (p + 1) ≤ c := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, by simpa using hc.le⟩
  · have hm_pos : (0 : ℝ) < 8 * (m : ℝ) := by positivity
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (div_pos hc hm_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨p, ?_⟩
    have hpow : (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ p :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ p)
    calc 8 * (m : ℝ) * (1 / 2 : ℝ) ^ (p + 1)
        ≤ 8 * (m : ℝ) * (1 / 2 : ℝ) ^ p := mul_le_mul_of_nonneg_left hpow hm_pos.le
      _ ≤ 8 * (m : ℝ) * (c / (8 * (m : ℝ))) := mul_le_mul_of_nonneg_left hp.le hm_pos.le
      _ = c := mul_div_cancel₀ c hm_pos.ne'

private theorem differentiable_tprod_local {ι : Type*} {g : ι → ℂ → ℂ}
    (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hloc : ∀ R : ℝ, HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R)) :
    Differentiable ℂ (fun z ↦ ∏' i : ι, g i z) := fun z ↦
  ((hloc (‖z‖ + 1)).differentiableOn
    (Eventually.of_forall fun _ ↦ (Differentiable.fun_finsetProd fun i _ ↦
      hg_diff i).differentiableOn) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (by simp [mem_ball]))

private theorem hasProdLocallyUniformlyOn_one_add_sub {ι : Type*} {g : ι → ℂ → ℂ} {u : ι → ℝ}
    (R : ℝ) (hu : Summable u) (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hbd : ∀ᶠ i : ι in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖g i z - 1‖ ≤ u i) :
    HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R) := by
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu
    (hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz))
    (fun i ↦ ((hg_diff i).continuous.sub continuous_const).continuousOn)
  have h1 : (fun i z ↦ 1 + (g i z - 1)) = g := by ext i z; ring
  have h2 : (fun z ↦ ∏' i : ι, (1 + (g i z - 1))) = fun z ↦ ∏' i : ι, g i z := by
    funext z; exact tprod_congr fun i ↦ by ring
  rwa [h1, h2] at hprod

/-- **Weierstrass's divisor-realization theorem**: for any multiplicity function $m : \mathbb{C} \to
\mathbb{N}$ whose support $\{z \in \mathbb{C} \mid m(z) \neq 0\}$ is closed and discrete in
$\mathbb{C}$, there exists a nonzero entire function $f \in \mathcal{O}(\mathbb{C})$ whose
vanishing order at every $z \in \mathbb{C}$ equals $m(z)$. -/
theorem exists_orderAt_eq {m : ℂ → ℕ} (hclosed : IsClosed (Function.support m))
    (hdisc : IsDiscrete (Function.support m)) :
    ∃ f : EntireFunction, f ≠ 0 ∧ ∀ z : ℂ, f.orderAt z = m z := by
  classical
  let S : Set ℂ := {s : ℂ | s ≠ 0 ∧ m s ≠ 0}
  have hS_fin : ∀ R : ℝ, (S ∩ closedBall (0 : ℂ) R).Finite := by
    intro R
    exact (finite_inter_closedBall_of_isClosed_isDiscrete hclosed hdisc R).subset fun s hs ↦
      ⟨hs.1.2, hs.2⟩
  let shellSet : ℕ → Set ℂ := fun k ↦ {s : ℂ | s ∈ S ∧ (k : ℝ) ≤ ‖s‖ ∧ ‖s‖ < (k : ℝ) + 1}
  have hshell_fin : ∀ k : ℕ, (shellSet k).Finite := fun k ↦
    (hS_fin ((k : ℝ) + 1)).subset fun s hs ↦ ⟨hs.1, by simp [mem_closedBall, hs.2.2.le]⟩
  let shellCard : ℕ → ℕ := fun k ↦ (hshell_fin k).toFinset.card
  let uNat : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k / ((shellCard k : ℝ) + 1)
  have huNat_pos : ∀ k : ℕ, 0 < uNat k := fun k ↦ by positivity
  have hp_ex : ∀ s : S, ∃ p : ℕ,
      8 * (m s.val : ℝ) * (1 / 2 : ℝ) ^ (p + 1) ≤ uNat (Nat.floor ‖s.val‖) :=
    fun s ↦ exists_genus_bound (m s.val) (uNat (Nat.floor ‖s.val‖)) (huNat_pos _)
  choose genus hgenus using hp_ex
  let gTerm : S → ℂ → ℂ := fun s z ↦
    weierstrassFactor (genus s) (z / s.val) ^ (m s.val)
  have hg_diff : ∀ s : S, Differentiable ℂ (gTerm s) := fun s ↦
    ((differentiable_weierstrassFactor (genus s)).comp
      (differentiable_id.div_const s.val)).pow _
  let u : S → ℝ := fun s ↦ uNat (Nat.floor ‖s.val‖)
  have hu_nonneg : ∀ s : S, 0 ≤ u s := fun s ↦ (huNat_pos _).le
  have hu_sum : Summable u := by
    refine summable_of_sum_le (c := 2) hu_nonneg fun F ↦ ?_
    let K := F.sup (fun s : S ↦ Nat.floor ‖s.val‖)
    have hmaps : ∀ s ∈ F, Nat.floor ‖s.val‖ ∈ Finset.range (K + 1) := fun s hs ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun s : S ↦ Nat.floor ‖s.val‖) hs))
    calc ∑ s ∈ F, u s
        = ∑ k ∈ Finset.range (K + 1), ∑ s ∈ F.filter (fun s ↦ Nat.floor ‖s.val‖ = k), u s :=
          (Finset.sum_fiberwise_of_maps_to hmaps u).symm
      _ ≤ ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let Fk := F.filter fun s ↦ Nat.floor ‖s.val‖ = k
          have hFk_card : Fk.card ≤ shellCard k := by
            refine Finset.card_le_card_of_injOn (fun s ↦ s.val) (fun s hs ↦ ?_)
              (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
            have hk : Nat.floor ‖s.val‖ = k := (Finset.mem_filter.mp hs).2
            rw [Finset.mem_coe, Finite.mem_toFinset]
            refine ⟨s.property, ?_, ?_⟩
            · exact (Nat.floor_le (norm_nonneg s.val)).trans' (by exact_mod_cast hk.ge)
            · exact (Nat.lt_floor_add_one ‖s.val‖).trans_eq
                (congrArg (fun n : ℕ ↦ (n : ℝ) + 1) hk)
          have hsum_eq : ∑ s ∈ Fk, u s = (Fk.card : ℝ) * uNat k := by
            calc ∑ s ∈ Fk, u s = ∑ _s ∈ Fk, uNat k :=
                  Finset.sum_congr rfl fun s hs ↦ by
                    dsimp [u]
                    rw [(Finset.mem_filter.mp hs).2]
              _ = (Fk.card : ℝ) * uNat k := by simp
          rw [hsum_eq]
          dsimp [uNat]
          calc (Fk.card : ℝ) * ((1 / 2 : ℝ) ^ k / ((shellCard k : ℝ) + 1))
              = ((Fk.card : ℝ) / ((shellCard k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k := by ring
            _ ≤ 1 * (1 / 2 : ℝ) ^ k := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_one (by positivity)]
                exact_mod_cast (hFk_card.trans (Nat.le_succ _))
            _ = (1 / 2 : ℝ) ^ k := one_mul _
      _ ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
          have hrew : ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by ring
          linarith
  have hbd : ∀ R : ℝ, ∀ᶠ s : S in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖gTerm s z - 1‖ ≤ u s := by
    intro R
    let N : ℕ := max (Nat.ceil (2 * max R 0)) 1
    have hfin_N : {s : S | ‖s.val‖ ≤ N}.Finite :=
      ((hS_fin N).preimage Subtype.val_injective.injOn).subset fun s hs ↦
        ⟨s.property, by simpa [mem_closedBall] using hs⟩
    filter_upwards [hfin_N.eventually_cofinite_notMem] with s hs_far z hz
    have hN_lt : (N : ℝ) < ‖s.val‖ := lt_of_not_ge hs_far
    have hs_pos : 0 < ‖s.val‖ := lt_of_le_of_lt (by positivity) hN_lt
    have hR_half : 2 * max R 0 ≤ ‖s.val‖ := by
      have hceil : 2 * max R 0 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 1)
      exact hceil.trans hN_lt.le
    have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
    have hzs_half : ‖z / s.val‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hs_pos]
      linarith
    have hu_le_one : u s ≤ 1 := by
      dsimp [u, uNat]
      rw [div_le_one (by positivity)]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans
        (by linarith [Nat.cast_nonneg (α := ℝ) (shellCard (Nat.floor ‖s.val‖))])
    have hgen := hgenus s
    have hm_pow : 8 * (m s.val : ℝ) * ‖z / s.val‖ ^ (genus s + 1) ≤ u s := by
      calc 8 * (m s.val : ℝ) * ‖z / s.val‖ ^ (genus s + 1)
          ≤ 8 * (m s.val : ℝ) * (1 / 2 : ℝ) ^ (genus s + 1) := by gcongr
        _ ≤ u s := hgen
    have hm_4 : 4 * (m s.val : ℝ) * ‖z / s.val‖ ^ (genus s + 1) ≤ 1 := by
      have h0 : 0 ≤ (m s.val : ℝ) * ‖z / s.val‖ ^ (genus s + 1) := by positivity
      linarith [hm_pow.trans hu_le_one]
    exact (norm_weierstrassFactor_pow_sub_one_le hzs_half hm_4).trans hm_pow
  have hloc : ∀ R : ℝ,
      HasProdLocallyUniformlyOn gTerm (fun z ↦ ∏' s : S, gTerm s z) (ball (0 : ℂ) R) :=
    fun R ↦ hasProdLocallyUniformlyOn_one_add_sub R hu_sum hg_diff (hbd R)
  let P_fun : ℂ → ℂ := fun z ↦ ∏' s : S, gTerm s z
  let P : EntireFunction := ⟨P_fun, differentiable_tprod_local hg_diff hloc⟩
  have hP_zero : P 0 = 1 := by
    change (∏' s : S, gTerm s 0) = 1
    simp [gTerm]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun f : EntireFunction ↦ f 0) h0
    rw [hP_zero, zero_apply] at this
    exact one_ne_zero this
  have hP_ord_mem : ∀ w : S, P.orderAt w.val = m w.val := by
    intro w
    let g' : S → ℂ → ℂ := fun s z ↦ if s = w then 1 else gTerm s z
    have hg'_diff : ∀ s : S, Differentiable ℂ (g' s) := fun s ↦ by
      by_cases hsw : s = w
      · subst hsw; simp [g']
      · simpa [g', hsw] using hg_diff s
    have hg'_bd : ∀ R : ℝ, ∀ᶠ s : S in cofinite,
        ∀ z ∈ closedBall (0 : ℂ) R, ‖g' s z - 1‖ ≤ u s := by
      intro R
      filter_upwards [hbd R] with s hs z hz
      by_cases hsw : s = w
      · simp only [g', hsw, ↓reduceIte, sub_self, norm_zero]
        exact hu_nonneg w
      · simpa [g', hsw] using hs z hz
    have hPw_diff : Differentiable ℂ (fun z ↦ ∏' s : S, g' s z) :=
      differentiable_tprod_local hg'_diff fun R ↦
        hasProdLocallyUniformlyOn_one_add_sub R hu_sum hg'_diff (hg'_bd R)
    let Pw : EntireFunction := ⟨fun z ↦ ∏' s : S, g' s z, hPw_diff⟩
    have hg'_norm_sum : ∀ z : ℂ, Summable (fun s : S ↦ ‖g' s z - 1‖) := fun z ↦ by
      refine hu_sum.of_norm_bounded_eventually ?_
      filter_upwards [hg'_bd ‖z‖] with s hs
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hs z (mem_closedBall_zero_iff.mpr le_rfl)
    have hPw_ne : Pw w.val ≠ 0 := by
      have hne_all : ∀ s : S, 1 + (g' s w.val - 1) ≠ 0 := by
        intro s
        rw [add_sub_cancel]
        by_cases hsw : s = w
        · simp [g', hsw]
        · simp only [g', ite_eq_right hsw, gTerm]
          refine pow_ne_zero _
            ((weierstrassFactor_eq_zero_iff (genus s)).not.mpr fun hdiv ↦ ?_)
          exact hsw (Subtype.ext ((div_eq_one_iff_eq s.property.1).mp hdiv).symm)
      change (∏' s : S, g' s w.val) ≠ 0
      simpa only [add_sub_cancel] using
        tprod_one_add_ne_zero_of_summable hne_all (hg'_norm_sum w.val)
    have hP_split : P = ⟨gTerm w, hg_diff w⟩ * Pw := by
      ext z
      have hm_upd : Multipliable (Function.update (fun s : S ↦ gTerm s z) w 1) := by
        have heq : Function.update (fun s : S ↦ gTerm s z) w 1 =
            fun s : S ↦ 1 + (g' s z - 1) := by
          funext s
          by_cases hsw : s = w <;> simp [Function.update, g', hsw]
        rw [heq]
        exact multipliable_one_add_of_summable (hg'_norm_sum z)
      exact Multipliable.tprod_eq_mul_tprod_ite' w hm_upd
    have hPw_ord : Pw.orderAt w.val = 0 := orderAt_eq_zero_iff.mpr hPw_ne
    have hgw_ord : (⟨gTerm w, hg_diff w⟩ : EntireFunction).orderAt w.val = m w.val := by
      have hpow : (⟨gTerm w, hg_diff w⟩ : EntireFunction) =
          (⟨fun z ↦ weierstrassFactor (genus w) (z / w.val),
            (differentiable_weierstrassFactor _).comp
              (differentiable_id.div_const w.val)⟩ :
              EntireFunction) ^ (m w.val) := by
        ext z
        change gTerm w z = (weierstrassFactor (genus w) (z / w.val)) ^ (m w.val)
        rfl
      rw [hpow, orderAt_pow, orderAt_def]
      have hcomp : analyticOrderAt
          (fun z ↦ weierstrassFactor (genus w) (z / w.val)) w.val = 1 := by
        let φ : ℂ → ℂ := fun z ↦ (w.val)⁻¹ * z
        have hφ : AnalyticAt ℂ φ w.val := by fun_prop
        have hderiv : _root_.deriv φ w.val ≠ 0 := by
          have hd : HasDerivAt φ ((w.val)⁻¹ * 1) w.val :=
            (hasDerivAt_id w.val).const_mul (w.val)⁻¹
          rw [mul_one] at hd
          rw [hd.deriv]
          exact inv_ne_zero w.property.1
        have hfun : (fun z ↦ weierstrassFactor (genus w) (z / w.val)) =
            weierstrassFactor (genus w) ∘ φ := by
          ext z; simp [φ, div_eq_mul_inv, mul_comm]
        have hφw : φ w.val = 1 := by simp [φ, inv_mul_cancel₀ w.property.1]
        rw [hfun, analyticOrderAt_comp_of_deriv_ne_zero hφ hderiv, hφw,
          analyticOrderAt_weierstrassFactor_one]
      rw [show ((⟨fun z ↦ weierstrassFactor (genus w) (z / w.val), _⟩ :
          EntireFunction) : ℂ → ℂ) =
          fun z ↦ weierstrassFactor (genus w) (z / w.val) from rfl, hcomp, mul_one]
    rw [hP_split, orderAt_mul, hgw_ord, hPw_ord, add_zero]
  have hP_ord_notMem : ∀ z : ℂ, z ∉ S → P.orderAt z = 0 := by
    intro z hzS
    rw [orderAt_eq_zero_iff]
    have hnorm_sum : Summable fun s : S ↦ ‖gTerm s z - 1‖ := by
      refine hu_sum.of_norm_bounded_eventually ?_
      filter_upwards [hbd ‖z‖] with s hs
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hs z (mem_closedBall_zero_iff.mpr le_rfl)
    have hne_all : ∀ s : S, 1 + (gTerm s z - 1) ≠ 0 := by
      intro s
      rw [add_sub_cancel]
      refine pow_ne_zero _ ((weierstrassFactor_eq_zero_iff (genus s)).not.mpr fun hdiv ↦ ?_)
      have hzs : z = s.val := (div_eq_one_iff_eq s.property.1).mp hdiv
      exact hzS (hzs ▸ s.property)
    change (∏' s : S, gTerm s z) ≠ 0
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne_all hnorm_sum
  refine ⟨coord ^ (m 0) * P, mul_ne_zero (pow_ne_zero _ (fun h0 ↦ by
    have h1 := congrArg (fun g : EntireFunction ↦ g 1) h0
    simp at h1)) hP_ne, fun z ↦ ?_⟩
  rw [orderAt_mul, orderAt_pow]
  rcases eq_or_ne z 0 with rfl | hz0
  · have hcoord0 : coord.orderAt 0 = 1 := by
      rw [show coord = coord - const 0 by ext w; simp]
      exact orderAt_coord_sub_self 0
    have h0_notMem : (0 : ℂ) ∉ S := fun h ↦ h.1 rfl
    rw [hcoord0, mul_one, hP_ord_notMem 0 h0_notMem, add_zero]
  · have hcoord_z : coord.orderAt z = 0 := by
      simpa using orderAt_coord_sub_of_ne hz0
    rw [hcoord_z, mul_zero, zero_add]
    by_cases hmz : m z = 0
    · rw [hmz, Nat.cast_zero]
      exact hP_ord_notMem z fun h ↦ h.2 hmz
    · exact hP_ord_mem ⟨z, hz0, hmz⟩

/-- Every closed discrete subset $S \subseteq \mathbb{C}$ is the exact simple-zero set of a nonzero
entire function. -/
theorem exists_zeroSet_eq {S : Set ℂ} (hclosed : IsClosed S) (hdisc : IsDiscrete S) :
    ∃ f : EntireFunction, f ≠ 0 ∧ f.zeroSet = S ∧ ∀ s ∈ S, f.orderAt s = 1 := by
  classical
  let m : ℂ → ℕ := fun z ↦ if z ∈ S then 1 else 0
  have hsupp : Function.support m = S := by
    ext z
    simp [m]
  obtain ⟨f, hf_ne, hord⟩ := exists_orderAt_eq (m := m) (hsupp ▸ hclosed) (hsupp ▸ hdisc)
  refine ⟨f, hf_ne, ?_, fun s hs ↦ by simpa [m, hs] using hord s⟩
  ext z
  rw [mem_zeroSet_iff, ← orderAt_pos_iff, hord z]
  by_cases hz : z ∈ S <;> simp [m, hz]

end WeierstrassTheorem

section IntegerInterpolation

private theorem isClosed_intRange_and_isDiscrete :
    let S : Set ℂ := Set.range (fun k : ℤ ↦ (k : ℂ))
    IsClosed (((↑) : ↥(univ : Set ℂ) → ℂ) ⁻¹' S) ∧ IsDiscrete S := by
  intro S
  have hfin : ∀ K ⊆ (univ : Set ℂ), IsCompact K → (S ∩ K).Finite := by
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
    refine ((Finset.Icc (-(N : ℤ)) N).image (fun k : ℤ ↦ (k : ℂ))).finite_toSet.subset ?_
    rintro z ⟨⟨k, rfl⟩, hzK⟩
    have hnorm : |(k : ℝ)| ≤ R := by
      simpa [Complex.norm_intCast] using mem_closedBall_zero_iff.mp (hR hzK)
    have hk_lt : |k| < (N : ℤ) := by
      exact_mod_cast (hnorm.trans (le_max_left R 0)).trans_lt hN
    refine Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ?_))
    exact abs_le.mp hk_lt.le
  exact (isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite
    isOpen_univ (subset_univ S)).mpr hfin

/-- **Entire interpolation on $\mathbb{Z}$**: for every sequence $a : \mathbb{Z} \to \mathbb{C}$,
there exists an entire function $f \in \mathcal{O}(\mathbb{C})$ satisfying $f(k) = a(k)$ for all
$k \in \mathbb{Z}$. -/
theorem exists_int_eq (a : ℤ → ℂ) :
    ∃ f : EntireFunction, ∀ k : ℤ, f (k : ℂ) = a k := by
  classical
  let S : Set ℂ := Set.range (fun k : ℤ ↦ (k : ℂ))
  have hcd := isClosed_intRange_and_isDiscrete
  let res : ℂ → ℂ := fun z ↦
    if h : ∃ k : ℤ, z = k then a h.choose / sinePi.deriv z else 0
  obtain ⟨g, hg_diff, hg_mer, hg_real, _⟩ :=
    Complex.exists_meromorphicOn_simple_poles_with_residues isOpen_univ (subset_univ S) hcd.1 hcd.2
      res
  let f₀ := toMeromorphicNFOn (fun z : ℂ ↦ sinePi z * g z) univ
  have hf₀_mero : MeromorphicOn (fun z : ℂ ↦ sinePi z * g z) univ :=
    (sinePi.analyticOnNhd univ).meromorphicOn.mul hg_mer
  have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hsinePi_deriv_ne : ∀ k : ℤ, sinePi.deriv (k : ℂ) ≠ 0 := by
    intro k
    have hd : HasDerivAt (fun z : ℂ ↦ _root_.Complex.sin (Real.pi * z))
        (_root_.Complex.cos (Real.pi * (k : ℂ)) * Real.pi) (k : ℂ) := by
      have hmul : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) Real.pi (k : ℂ) := by
        simpa using (hasDerivAt_id (k : ℂ)).const_mul (Real.pi : ℂ)
      exact (Complex.hasDerivAt_sin _).comp (k : ℂ) hmul
    have hfn : (sinePi : ℂ → ℂ) = fun z : ℂ ↦ _root_.Complex.sin (Real.pi * z) := by
      ext z; simp
    rw [deriv_apply, hfn, hd.deriv]
    have hcos : _root_.Complex.cos (Real.pi * (k : ℂ)) ≠ 0 := by
      have hreal : _root_.Complex.cos (Real.pi * (k : ℂ)) =
          ((Real.cos ((k : ℤ) * Real.pi) : ℝ) : ℂ) := by
        rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
      rw [hreal, Real.cos_int_mul_pi]
      exact_mod_cast zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)
    exact mul_ne_zero hcos (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hf₀_an_at_int : ∀ k : ℤ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (k : ℂ) ∧
      ((fun z : ℂ ↦ sinePi z * g z) =ᶠ[𝓝[≠] (k : ℂ)] h) ∧ h (k : ℂ) = a k := by
    intro k
    have hkS : (k : ℂ) ∈ S := ⟨k, rfl⟩
    obtain ⟨V, hVo, hkV, _, r, hr_diff, hEq⟩ :=
      (Complex.realizesPrincipalPartsOn_iff.mp hg_real).2 (k : ℂ) hkS
    have hr_an : AnalyticAt ℂ r (k : ℂ) := hr_diff.analyticAt (hVo.mem_nhds hkV)
    have hres_k : res (k : ℂ) = a k / sinePi.deriv (k : ℂ) := by
      dsimp only [res]
      split_ifs with hex
      · exact congrArg (fun m : ℤ ↦ a m / sinePi.deriv (k : ℂ))
          (Int.cast_injective hex.choose_spec.symm)
      · exact False.elim (hex ⟨k, rfl⟩)
    let h : ℂ → ℂ := fun z ↦ dslope (sinePi : ℂ → ℂ) (k : ℂ) z * res (k : ℂ) + sinePi z * r z
    refine ⟨h, ((sinePi.analyticAt (k : ℂ)).dslope (k : ℂ)).mul analyticAt_const |>.add
      ((sinePi.analyticAt (k : ℂ)).mul hr_an), ?_, ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hkV), self_mem_nhdsWithin]
        with z hzV hzne
      have hgz := hEq z ⟨hzV, hzne⟩
      simp only [principalPartFun_apply, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hgz
      have hsine_eq : sinePi z = (z - (k : ℂ)) * dslope (sinePi : ℂ → ℂ) (k : ℂ) z := by
        have hk0 : sinePi (k : ℂ) = 0 := sinePi_eq_zero_iff.mpr ⟨k, rfl⟩
        rw [dslope_of_ne _ hzne, slope_def_field, hk0, sub_zero,
          mul_div_cancel₀ _ (sub_ne_zero.mpr hzne)]
      have hsub : z - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      dsimp only [h]
      rw [hgz]
      calc sinePi z * (res (k : ℂ) * (z - (k : ℂ))⁻¹ + r z)
          = dslope (sinePi : ℂ → ℂ) (k : ℂ) z * res (k : ℂ) *
              ((z - (k : ℂ)) * (z - (k : ℂ))⁻¹) +
              (z - (k : ℂ)) * dslope (sinePi : ℂ → ℂ) (k : ℂ) z * r z := by
              rw [hsine_eq]; ring
        _ = dslope (sinePi : ℂ → ℂ) (k : ℂ) z * res (k : ℂ) +
              (z - (k : ℂ)) * dslope (sinePi : ℂ → ℂ) (k : ℂ) z * r z := by
              rw [mul_inv_cancel₀ hsub, mul_one]
        _ = dslope (sinePi : ℂ → ℂ) (k : ℂ) z * res (k : ℂ) + sinePi z * r z := by
              rw [← hsine_eq]
    · simp only [h, dslope_same, ← deriv_apply, hres_k,
        sinePi_eq_zero_iff.mpr ⟨k, rfl⟩, zero_mul, add_zero]
      exact mul_div_cancel₀ _ (hsinePi_deriv_ne k)
  have hf₀_an : AnalyticOnNhd ℂ f₀ univ := by
    intro z _
    by_cases hzS : z ∈ S
    · obtain ⟨k, rfl⟩ := hzS
      obtain ⟨h, hh_an, hh_eq, _⟩ := hf₀_an_at_int k
      have hf₀_eq : f₀ =ᶠ[𝓝[≠] (k : ℂ)] h :=
        (hf₀_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans hh_eq
      have hord : 0 ≤ meromorphicOrderAt f₀ (k : ℂ) := by
        rw [meromorphicOrderAt_congr hf₀_eq]
        exact hh_an.meromorphicOrderAt_nonneg
      exact (hf₀_nf (mem_univ _)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
    · have hS_closed : IsClosed S := by
        simpa [Homeomorph.Set.univ] using (Homeomorph.Set.univ ℂ).isClosed_image.mpr hcd.1
      have hz_open : univ \ S ∈ 𝓝 z := (isOpen_univ.sdiff hS_closed).mem_nhds ⟨mem_univ z, hzS⟩
      have hg_an : AnalyticAt ℂ g z :=
        (hg_diff.mono (subset_refl _)).analyticAt hz_open
      have hord : 0 ≤ meromorphicOrderAt f₀ z := by
        rw [meromorphicOrderAt_toMeromorphicNFOn hf₀_mero (mem_univ z)]
        exact ((sinePi.analyticAt z).mul hg_an).meromorphicOrderAt_nonneg
      exact (hf₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  let f : EntireFunction := ⟨f₀, fun z ↦ (hf₀_an z (mem_univ z)).differentiableAt⟩
  refine ⟨f, fun k ↦ ?_⟩
  obtain ⟨h, hh_an, hh_eq, hhk⟩ := hf₀_an_at_int k
  have hf₀_eq : f₀ =ᶠ[𝓝[≠] (k : ℂ)] h :=
    (hf₀_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans hh_eq
  have hcont :=
    ((hf₀_an (k : ℂ) (mem_univ _)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hh_an.continuousAt).mp hf₀_eq
  exact hcont.eq_of_nhds.trans hhk

/-- **Nonvanishing entire interpolation on $\mathbb{Z}$**: for every sequence $a : \mathbb{Z} \to
\mathbb{C} \setminus \{0\}$, there exists a unit $u \in \mathcal{O}(\mathbb{C})^\times$ (a
nowhere-vanishing entire function) satisfying $u(k) = a(k)$ for all $k \in \mathbb{Z}$. -/
theorem exists_isUnit_int_eq {a : ℤ → ℂ} (ha : ∀ k : ℤ, a k ≠ 0) :
    ∃ u : EntireFunction, IsUnit u ∧ ∀ k : ℤ, u (k : ℂ) = a k := by
  obtain ⟨f, hf⟩ := exists_int_eq (fun k ↦ Complex.log (a k))
  refine ⟨f.exp, isUnit_iff.mpr (fun z ↦ by rw [exp_apply]; exact Complex.exp_ne_zero _),
    fun k ↦ ?_⟩
  rw [exp_apply, hf k, Complex.exp_log (ha k)]

end IntegerInterpolation

end EntireFunction

end Complex
