module

public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Newton

import PaperLib.Dynamics.Complex.Multiplier.Invariance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Attracting Basins, Local Contraction and Expansion, and Newton Iteration

This module develops topological attracting basins and cycle attracting basins for general self-maps
on topological spaces, quantitative local geometric contraction and basin openness for attracting
fixed and periodic points over nontrivially normed fields, local expansion and fixed-point isolation
near repelling fixed points, and superattracting simple roots with local quadratic convergence for
`Polynomial.newtonMap`.

## Main declarations

- `Dynamics.attractingBasin`, `Dynamics.cycleAttractingBasin`,
  `Dynamics.preimage_attractingBasin`, `Dynamics.preimage_cycleAttractingBasin`,
  `Dynamics.eq_iterate_of_nonempty_inter_cycleAttractingBasin`: topological attracting basins,
  complete invariance, Hausdorff disjointness, and cycle-basin intersection rigidity.
- `Dynamics.IsAttractingFixedPt.exists_ball_mapsTo_and_norm_iterate_le`,
  `Dynamics.IsAttractingFixedPt.isOpen_attractingBasin`,
  `Dynamics.IsAttractingPeriodicPt.isOpen_cycleAttractingBasin`,
  `Dynamics.IsRepellingFixedPt.exists_ball_le_norm_and_inter_fixedPoints_eq`,
  `Dynamics.IsRepellingFixedPt.exists_ball_inter_fixedPoints_eq`: quantitative contraction, basin
  openness, local expansion, and repelling fixed-point isolation.
- `Polynomial.X_sub_C_sq_dvd_mul_derivative_sub`, `Polynomial.newtonMap_eventuallyEq_sub_div`,
  `Polynomial.hasDerivAt_newtonMap_zero`, `Polynomial.isSuperattractingFixedPt_newtonMap`,
  `Polynomial.exists_norm_newtonMap_sub_le_sq`,
  `Polynomial.exists_ball_subset_attractingBasin_newtonMap`,
  `Polynomial.isSuperattractingFixedPt_newtonMap_X_sq_sub_one`: algebraic multiplicity divisibility,
  superattracting simple roots, and local quadratic convergence of Newton iteration.

## References

* U. A. Rozikov, *$p$-adic dynamical systems of the function $a x^{-2}$*, arXiv:2101.05750
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Dynamics

section TopologicalAttractingBasin

variable {α : Type*} [TopologicalSpace α]

/-- The attracting basin $\mathcal{A}(f, z_0) := \{z \in \alpha \mid f^{[n]}(z) \to z_0\}$. -/
def attractingBasin (f : α → α) (z₀ : α) : Set α :=
  {z : α | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (𝓝 z₀)}

/-- Definitional unfolding of `Dynamics.attractingBasin`. -/
lemma attractingBasin_def (f : α → α) (z₀ : α) :
    attractingBasin f z₀ = {z : α | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (𝓝 z₀)} := rfl

/-- Membership characterization for `Dynamics.attractingBasin`. -/
@[simp, grind =] lemma mem_attractingBasin_iff {f : α → α} {z₀ z : α} :
    z ∈ attractingBasin f z₀ ↔ Tendsto (fun n : ℕ ↦ f^[n] z) atTop (𝓝 z₀) := Iff.rfl

/-- The cycle attracting basin
$\mathcal{A}_n(f, z_0) := \bigcup_{j=0}^{n-1} \mathcal{A}(f^{[n]}, f^{[j]}(z_0))$. -/
def cycleAttractingBasin (f : α → α) (n : ℕ) (z₀ : α) : Set α :=
  ⋃ j ∈ Finset.range n, attractingBasin (f^[n]) (f^[j] z₀)

/-- Definitional unfolding of `Dynamics.cycleAttractingBasin`. -/
lemma cycleAttractingBasin_def (f : α → α) (n : ℕ) (z₀ : α) :
    cycleAttractingBasin f n z₀ = ⋃ j ∈ Finset.range n, attractingBasin (f^[n]) (f^[j] z₀) := rfl

/-- Membership characterization for `Dynamics.cycleAttractingBasin`. -/
@[simp, grind =] lemma mem_cycleAttractingBasin_iff {f : α → α} {n : ℕ} {z₀ z : α} :
    z ∈ cycleAttractingBasin f n z₀ ↔ ∃ j < n, z ∈ attractingBasin (f^[n]) (f^[j] z₀) := by
  simp [cycleAttractingBasin_def]

/-- The $0$-cycle attracting basin is empty. -/
@[simp] lemma cycleAttractingBasin_zero (f : α → α) (z₀ : α) :
    cycleAttractingBasin f 0 z₀ = ∅ := by simp [cycleAttractingBasin_def]

/-- The $1$-cycle attracting basin coincides with `Dynamics.attractingBasin`. -/
lemma cycleAttractingBasin_one (f : α → α) (z₀ : α) :
    cycleAttractingBasin f 1 z₀ = attractingBasin f z₀ := by ext z; simp

/-- Complete invariance $f^{-1}(\mathcal{A}(f, z_0)) = \mathcal{A}(f, z_0)$. -/
@[simp] theorem preimage_attractingBasin (f : α → α) (z₀ : α) :
    f ⁻¹' attractingBasin f z₀ = attractingBasin f z₀ := by
  ext z
  simp only [Set.mem_preimage, mem_attractingBasin_iff, ← Function.iterate_succ_apply]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ f^[n] z) 1

/-- Forward invariance of `Dynamics.attractingBasin`. -/
theorem mapsTo_attractingBasin (f : α → α) (z₀ : α) :
    Set.MapsTo f (attractingBasin f z₀) (attractingBasin f z₀) :=
  fun _ hz ↦ (Set.ext_iff.mp (preimage_attractingBasin f z₀) _).mpr hz

/-- Iterated preimage invariance $(f^{[k]})^{-1}(\mathcal{A}(f, z_0)) = \mathcal{A}(f, z_0)$. -/
@[simp] theorem preimage_iterate_attractingBasin (f : α → α) (z₀ : α) (k : ℕ) :
    f^[k] ⁻¹' attractingBasin f z₀ = attractingBasin f z₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, preimage_attractingBasin]

/-- Every fixed point $z_0$ of $f$ belongs to $\mathcal{A}(f, z_0)$. -/
theorem _root_.Function.IsFixedPt.mem_attractingBasin {f : α → α} {z₀ : α}
    (hz₀ : Function.IsFixedPt f z₀) : z₀ ∈ attractingBasin f z₀ :=
  (tendsto_const_nhds (x := z₀)).congr fun n ↦ (hz₀.iterate n).symm

/-- In a Hausdorff space, distinct points have disjoint attracting basins. -/
theorem disjoint_attractingBasin [T2Space α] {f : α → α} {z₀ w₀ : α} (hne : z₀ ≠ w₀) :
    Disjoint (attractingBasin f z₀) (attractingBasin f w₀) :=
  Set.disjoint_left.mpr fun _ hxz hxw ↦ hne (tendsto_nhds_unique hxz hxw)

/-- In a Hausdorff space, $\mathcal{A}(f, z_0) \cap \mathcal{A}(f, w_0) = \emptyset$ for
$z_0 \ne w_0$. -/
theorem inter_attractingBasin_eq_empty [T2Space α] {f : α → α} {z₀ w₀ : α} (hne : z₀ ≠ w₀) :
    attractingBasin f z₀ ∩ attractingBasin f w₀ = ∅ := (disjoint_attractingBasin hne).eq_bot

/-- Every $p$-periodic point $z_0$ ($p \ge 1$) belongs to $\mathcal{A}_p(f, z_0)$. -/
theorem mem_cycleAttractingBasin_of_isPeriodicPt {f : α → α} {p : ℕ} {z₀ : α}
    (hp : 0 < p) (hz₀ : Function.IsPeriodicPt f p z₀) : z₀ ∈ cycleAttractingBasin f p z₀ :=
  mem_cycleAttractingBasin_iff.mpr ⟨0, hp, hz₀.mem_attractingBasin⟩

/-- For continuous $f$ and $p$-periodic $z_0$, $\mathcal{A}(f^{[p]}, f^{[j]}(z_0)) =
(f^{[p - j]})^{-1}(\mathcal{A}(f^{[p]}, z_0))$ for $j \le p$. -/
theorem attractingBasin_iterate_eq_preimage {f : α → α} {p j : ℕ} {z₀ : α}
    (hf : Continuous f) (hz₀ : Function.IsPeriodicPt f p z₀) (hj : j ≤ p) :
    attractingBasin (f^[p]) (f^[j] z₀) = f^[p - j] ⁻¹' attractingBasin (f^[p]) z₀ := by
  ext x
  simp only [Set.mem_preimage, mem_attractingBasin_iff]
  constructor
  · intro hx
    have hlim := ((hf.iterate (p - j)).tendsto (f^[j] z₀)).comp hx
    have htarget : f^[p - j] (f^[j] z₀) = z₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]; exact hz₀
    rw [htarget] at hlim
    refine hlim.congr fun n ↦ ?_
    simp only [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_add_apply]
    congr 1; ring
  · intro hx
    have hlim := ((hf.iterate j).tendsto z₀).comp hx
    have hlim' : Tendsto (fun n : ℕ ↦ (f^[p])^[n + 1] x) atTop (𝓝 (f^[j] z₀)) := by
      refine hlim.congr fun n ↦ ?_
      simp only [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_add_apply]
      congr 1
      calc j + (p * n + (p - j)) = p * n + (j + (p - j)) := by ring
        _ = p * n + p := by rw [Nat.add_sub_of_le hj]
        _ = p * (n + 1) := by ring
    exact (tendsto_add_atTop_iff_nat 1).mp hlim'

/-- Complete invariance of `Dynamics.cycleAttractingBasin` for continuous $f$ and $p \ge 1$. -/
theorem preimage_cycleAttractingBasin {f : α → α} {p : ℕ} {z₀ : α}
    (hp : 0 < p) (hz₀ : Function.IsPeriodicPt f p z₀) (hf : Continuous f) :
    f ⁻¹' cycleAttractingBasin f p z₀ = cycleAttractingBasin f p z₀ := by
  ext x
  simp only [Set.mem_preimage, mem_cycleAttractingBasin_iff, mem_attractingBasin_iff]
  constructor
  · rintro ⟨j, _, hfx⟩
    have hlim := ((hf.iterate (p - 1)).tendsto (f^[j] z₀)).comp hfx
    have htarget : f^[p - 1] (f^[j] z₀) = f^[(p - 1 + j) % p] z₀ := by
      rw [← Function.iterate_add_apply, hz₀.iterate_mod_apply]
    rw [htarget] at hlim
    have hlim' : Tendsto (fun n : ℕ ↦ (f^[p])^[n + 1] x) atTop (𝓝 (f^[(p - 1 + j) % p] z₀)) := by
      refine hlim.congr fun n ↦ ?_
      simp only [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_succ_apply,
        ← Function.iterate_add_apply]
      congr 1
      calc p - 1 + (p * n + 1) = p * n + (p - 1 + 1) := by ring
        _ = p * n + p := by rw [Nat.sub_add_cancel hp]
        _ = p * (n + 1) := by ring
    exact ⟨(p - 1 + j) % p, Nat.mod_lt _ hp, (tendsto_add_atTop_iff_nat 1).mp hlim'⟩
  · rintro ⟨j, _, hx⟩
    have hlim := (hf.tendsto (f^[j] z₀)).comp hx
    have htarget : f (f^[j] z₀) = f^[(j + 1) % p] z₀ := by
      rw [← Function.iterate_succ_apply' f j z₀, ← hz₀.iterate_mod_apply]
    rw [htarget] at hlim
    refine ⟨(j + 1) % p, Nat.mod_lt _ hp, hlim.congr fun n ↦ ?_⟩
    simp only [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply']

/-- Forward invariance of `Dynamics.cycleAttractingBasin` for continuous $f$ and $p \ge 1$. -/
theorem mapsTo_cycleAttractingBasin {f : α → α} {p : ℕ} {z₀ : α}
    (hp : 0 < p) (hz₀ : Function.IsPeriodicPt f p z₀) (hf : Continuous f) :
    Set.MapsTo f (cycleAttractingBasin f p z₀) (cycleAttractingBasin f p z₀) :=
  fun _ hx ↦ (Set.ext_iff.mp (preimage_cycleAttractingBasin hp hz₀ hf) _).mpr hx

/-- In a Hausdorff space, if $\mathcal{A}_p(f, z_0) \cap \mathcal{A}_q(f, w_0) \ne \emptyset$ for
periodic points $z_0, w_0$ of periods $p, q \ge 1$, then $w_0 = f^{[j]}(z_0)$ for some $j < p$. -/
theorem eq_iterate_of_nonempty_inter_cycleAttractingBasin [T2Space α] {f : α → α}
    {p q : ℕ} {z₀ w₀ : α} (hp : 0 < p) (hz₀ : Function.IsPeriodicPt f p z₀)
    (hq : 0 < q) (hw₀ : Function.IsPeriodicPt f q w₀)
    (hinter : (cycleAttractingBasin f p z₀ ∩ cycleAttractingBasin f q w₀).Nonempty) :
    ∃ j < p, w₀ = f^[j] z₀ := by
  rcases hinter with ⟨x, hxp, hxq⟩
  rcases mem_cycleAttractingBasin_iff.mp hxp with ⟨a, _, hxa⟩
  rcases mem_cycleAttractingBasin_iff.mp hxq with ⟨b, hbq, hxb⟩
  have hmul_q : Tendsto (fun k : ℕ ↦ q * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hq) tendsto_id
  have hmul_p : Tendsto (fun k : ℕ ↦ p * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hp) tendsto_id
  have hsub1 : Tendsto (fun k : ℕ ↦ f^[p * q * k] x) atTop (𝓝 (f^[a] z₀)) :=
    (hxa.comp hmul_q).congr fun _ ↦ by
      simp only [Function.comp_apply, ← Function.iterate_mul, Nat.mul_assoc]
  have hsub2 : Tendsto (fun k : ℕ ↦ f^[p * q * k] x) atTop (𝓝 (f^[b] w₀)) :=
    (hxb.comp hmul_p).congr fun _ ↦ by
      simp only [Function.comp_apply, ← Function.iterate_mul]; congr 1; ring
  have hab : f^[a] z₀ = f^[b] w₀ := tendsto_nhds_unique hsub1 hsub2
  have hw_eq : w₀ = f^[q - b + a] z₀ := by
    have hstep := congr_arg (f^[q - b]) hab
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hbq.le, hw₀.eq] at hstep
    exact hstep.symm
  exact ⟨(q - b + a) % p, Nat.mod_lt _ hp, by rw [hz₀.iterate_mod_apply, hw_eq]⟩

end TopologicalAttractingBasin

section NormedContractionAndExpansion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Quantitative local geometric contraction near an attracting fixed point $z_0$ at rate
$\lVert f'(z_0) \rVert < \rho < 1$. -/
theorem IsAttractingFixedPt.exists_ball_mapsTo_and_norm_iterate_le {f : 𝕜 → 𝕜} {z₀ : 𝕜}
    (hf : IsAttractingFixedPt f z₀) {ρ : ℝ} (hderiv : ‖deriv f z₀‖ < ρ) (hρ : ρ < 1) :
    ∃ r > 0, Set.MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, ‖f z - z₀‖ ≤ ρ * ‖z - z₀‖) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ n : ℕ, ‖f^[n] z - z₀‖ ≤ ρ ^ n * ‖z - z₀‖) ∧
      Metric.ball z₀ r ⊆ attractingBasin f z₀ := by
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg _).trans hderiv.le
  have hε : 0 < ρ - ‖deriv f z₀‖ := sub_pos.mpr hderiv
  rcases Metric.mem_nhds_iff.mp (hf.differentiableAt.hasDerivAt.isLittleO.bound hε) with
    ⟨r, hr, hball⟩
  have hstep : ∀ z ∈ Metric.ball z₀ r, ‖f z - z₀‖ ≤ ρ * ‖z - z₀‖ := fun z hz ↦ by
    have hbound : ‖f z - f z₀ - (z - z₀) • deriv f z₀‖ ≤ (ρ - ‖deriv f z₀‖) * ‖z - z₀‖ := hball hz
    rw [hf.isFixedPt.eq, smul_eq_mul] at hbound
    have htri : ‖f z - z₀‖ ≤ ‖f z - z₀ - (z - z₀) * deriv f z₀‖ + ‖(z - z₀) * deriv f z₀‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (f z - z₀ - (z - z₀) * deriv f z₀) ((z - z₀) * deriv f z₀)
    rw [norm_mul] at htri; linarith
  have hmaps : Set.MapsTo f (Metric.ball z₀ r) (Metric.ball z₀ r) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hle1 : ρ * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right hρ.le (norm_nonneg _)
    linarith [hstep z (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hz))]
  have hiter : ∀ z ∈ Metric.ball z₀ r, ∀ n : ℕ, ‖f^[n] z - z₀‖ ≤ ρ ^ n * ‖z - z₀‖ := fun z hz n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep (f^[n] z) (hmaps.iterate n hz)).trans (mul_le_mul_of_nonneg_left ih hρ_nonneg)
  refine ⟨r, hr, hmaps, hstep, hiter, fun z hz ↦ ?_⟩
  rw [mem_attractingBasin_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (hiter z hz) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ).mul_const ‖z - z₀‖

private lemma attractingBasin_eq_iUnion_preimage_ball {f : 𝕜 → 𝕜} {z₀ : 𝕜} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball z₀ r ⊆ attractingBasin f z₀) :
    attractingBasin f z₀ = ⋃ n : ℕ, f^[n] ⁻¹' Metric.ball z₀ r := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_preimage]
  exact ⟨fun hz ↦ ((mem_attractingBasin_iff.mp hz).eventually (Metric.ball_mem_nhds z₀ hr)).exists,
    fun ⟨n, hn⟩ ↦ by
      have hmem : z ∈ f^[n] ⁻¹' attractingBasin f z₀ := hsub hn
      rwa [preimage_iterate_attractingBasin] at hmem⟩

/-- For continuous $f \colon \mathbb{K} \to \mathbb{K}$, the attracting basin of an attracting fixed
point is open. -/
theorem IsAttractingFixedPt.isOpen_attractingBasin {f : 𝕜 → 𝕜} {z₀ : 𝕜}
    (hf : IsAttractingFixedPt f z₀) (hcont : Continuous f) :
    IsOpen (attractingBasin f z₀) := by
  have hmid1 : ‖deriv f z₀‖ < (‖deriv f z₀‖ + 1) / 2 := by linarith [hf.norm_deriv_lt_one]
  have hmid2 : (‖deriv f z₀‖ + 1) / 2 < 1 := by linarith [hf.norm_deriv_lt_one]
  rcases hf.exists_ball_mapsTo_and_norm_iterate_le hmid1 hmid2 with ⟨r, hr, _, _, _, hsub⟩
  rw [attractingBasin_eq_iUnion_preimage_ball hr hsub]
  exact isOpen_iUnion fun n ↦ Metric.isOpen_ball.preimage (hcont.iterate n)

/-- For continuous $f \colon \mathbb{K} \to \mathbb{K}$, the cycle attracting basin of an attracting
$p$-periodic point is open. -/
theorem IsAttractingPeriodicPt.isOpen_cycleAttractingBasin {f : 𝕜 → 𝕜} {p : ℕ} {z₀ : 𝕜}
    (hf : IsAttractingPeriodicPt f p z₀) (hcont : Continuous f) :
    IsOpen (cycleAttractingBasin f p z₀) := by
  have hopen₀ : IsOpen (attractingBasin (f^[p]) z₀) :=
    hf.2.isOpen_attractingBasin (hcont.iterate p)
  rw [cycleAttractingBasin_def]
  refine isOpen_biUnion fun j hj ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range] at hj
  rw [attractingBasin_iterate_eq_preimage hcont hf.isPeriodicPt hj.le]
  exact hopen₀.preimage (hcont.iterate (p - j))

/-- Quantitative local expansion and fixed-point isolation near a repelling fixed point $z_0$ at
rate $1 < \sigma < \lVert f'(z_0) \rVert$. -/
theorem IsRepellingFixedPt.exists_ball_le_norm_and_inter_fixedPoints_eq {f : 𝕜 → 𝕜} {z₀ : 𝕜}
    (hf : IsRepellingFixedPt f z₀) {σ : ℝ} (hσ : 1 < σ) (hderiv : σ < ‖deriv f z₀‖) :
    ∃ r > 0, (∀ z ∈ Metric.ball z₀ r, σ * ‖z - z₀‖ ≤ ‖f z - z₀‖) ∧
      Metric.ball z₀ r ∩ Function.fixedPoints f = {z₀} := by
  have hε : 0 < ‖deriv f z₀‖ - σ := sub_pos.mpr hderiv
  rcases Metric.mem_nhds_iff.mp (hf.differentiableAt.hasDerivAt.isLittleO.bound hε) with
    ⟨r, hr, hball⟩
  have hexp : ∀ z ∈ Metric.ball z₀ r, σ * ‖z - z₀‖ ≤ ‖f z - z₀‖ := fun z hz ↦ by
    have hbound : ‖f z - f z₀ - (z - z₀) • deriv f z₀‖ ≤ (‖deriv f z₀‖ - σ) * ‖z - z₀‖ := hball hz
    rw [hf.isFixedPt.eq, smul_eq_mul] at hbound
    have hrev : ‖(z - z₀) * deriv f z₀‖ ≤ ‖f z - z₀‖ + ‖f z - z₀ - (z - z₀) * deriv f z₀‖ := by
      have htri := norm_add_le (f z - z₀) ((z - z₀) * deriv f z₀ - (f z - z₀))
      rwa [add_sub_cancel, norm_sub_rev ((z - z₀) * deriv f z₀)] at htri
    rw [norm_mul] at hrev; linarith
  refine ⟨r, hr, hexp, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hfix⟩
    have hfz : f z = z := hfix
    have hle : σ * ‖z - z₀‖ ≤ ‖z - z₀‖ := by simpa only [hfz] using hexp z hz
    have hnorm0 : ‖z - z₀‖ = 0 := by nlinarith [norm_nonneg (z - z₀)]
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  · rw [Set.singleton_subset_iff]; exact ⟨Metric.mem_ball_self hr, hf.isFixedPt⟩

/-- Every repelling fixed point is isolated in `Function.fixedPoints f`. -/
theorem IsRepellingFixedPt.exists_ball_inter_fixedPoints_eq {f : 𝕜 → 𝕜} {z₀ : 𝕜}
    (hf : IsRepellingFixedPt f z₀) :
    ∃ r > 0, Metric.ball z₀ r ∩ Function.fixedPoints f = {z₀} := by
  have hmid1 : 1 < (1 + ‖deriv f z₀‖) / 2 := by linarith [hf.one_lt_norm_deriv]
  have hmid2 : (1 + ‖deriv f z₀‖) / 2 < ‖deriv f z₀‖ := by linarith [hf.one_lt_norm_deriv]
  rcases hf.exists_ball_le_norm_and_inter_fixedPoints_eq hmid1 hmid2 with ⟨r, hr, _, hiso⟩
  exact ⟨r, hr, hiso⟩

end NormedContractionAndExpansion

end Dynamics

namespace Polynomial

section AlgebraicDivisibility

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, $P(r) = 0$ implies $(X - C(r))^2 \mid (X - C(r)) P' - P$. -/
theorem X_sub_C_sq_dvd_mul_derivative_sub {P : R[X]} {r : R} (hr : P.eval r = 0) :
    (X - C r) ^ 2 ∣ (X - C r) * P.derivative - P := by
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr hr
  refine ⟨G.derivative, ?_⟩
  rw [hG, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]; ring

end AlgebraicDivisibility

section NewtonMapSuperattracting

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma newtonMap_eq_sub_div_of_deriv_ne_zero {P : 𝕜[X]} {z : 𝕜}
    (hz : P.derivative.eval z ≠ 0) : P.newtonMap z = z - P.eval z / P.derivative.eval z := by
  rw [newtonMap_apply, coe_aeval_eq_eval, Ring.inverse_of_isUnit hz.isUnit]
  simp [div_eq_inv_mul]

/-- Wherever $P'(r) \ne 0$, `Polynomial.newtonMap` agrees with $z \mapsto z - P(z) / P'(z)$ on a
neighborhood of $r$. -/
theorem newtonMap_eventuallyEq_sub_div {P : 𝕜[X]} {r : 𝕜} (hderiv : P.derivative.eval r ≠ 0) :
    P.newtonMap =ᶠ[𝓝 r] fun z ↦ z - P.eval z / P.derivative.eval z :=
  ((P.derivative.hasDerivAt r).continuousAt.eventually_ne hderiv).mono fun _ hz ↦
    newtonMap_eq_sub_div_of_deriv_ne_zero hz

/-- At a simple root $r$ of $P \in \mathbb{K}[X]$, `Polynomial.newtonMap` has derivative $0$. -/
theorem hasDerivAt_newtonMap_zero {P : 𝕜[X]} {r : 𝕜} (hr : P.eval r = 0)
    (hderiv : P.derivative.eval r ≠ 0) : HasDerivAt P.newtonMap 0 r := by
  have hquot : HasDerivAt (fun z : 𝕜 ↦ P.eval z / P.derivative.eval z) 1 r := by
    have hd := (P.hasDerivAt r).div (P.derivative.hasDerivAt r) hderiv
    have hval : (P.derivative.eval r * P.derivative.eval r -
        P.eval r * P.derivative.derivative.eval r) / P.derivative.eval r ^ 2 = 1 := by
      rw [hr, zero_mul, sub_zero, sq, div_self (mul_ne_zero hderiv hderiv)]
    rwa [hval] at hd
  have hsub : HasDerivAt (fun z : 𝕜 ↦ z - P.eval z / P.derivative.eval z) (1 - 1) r :=
    (hasDerivAt_id r).sub hquot
  rw [sub_self] at hsub
  exact hsub.congr_of_eventuallyEq (newtonMap_eventuallyEq_sub_div hderiv)

/-- Every simple root $r$ of $P \in \mathbb{K}[X]$ is a superattracting fixed point of
`Polynomial.newtonMap`. -/
theorem isSuperattractingFixedPt_newtonMap {P : 𝕜[X]} {r : 𝕜} (hr : P.eval r = 0)
    (hderiv : P.derivative.eval r ≠ 0) :
    Dynamics.IsSuperattractingFixedPt P.newtonMap r := by
  have hfix : Function.IsFixedPt P.newtonMap r := by
    apply isFixedPt_newtonMap_of_aeval_eq_zero; rwa [coe_aeval_eq_eval]
  exact (hasDerivAt_newtonMap_zero hr hderiv).isSuperattractingFixedPt hfix

/-- Local quadratic convergence estimate $\lVert N_P(z) - r \rVert \le C \lVert z - r \rVert^2$ for
`Polynomial.newtonMap` near a simple root $r$ of $P \in \mathbb{K}[X]$. -/
theorem exists_norm_newtonMap_sub_le_sq {P : 𝕜[X]} {r : 𝕜} (hr : P.eval r = 0)
    (hderiv : P.derivative.eval r ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z ∈ Metric.ball r δ, ‖P.newtonMap z - r‖ ≤ C * ‖z - r‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ := X_sub_C_sq_dvd_mul_derivative_sub hr
  have hpos : 0 < ‖P.derivative.eval r‖ / 2 := half_pos (norm_pos_iff.mpr hderiv)
  have hev_d : ∀ᶠ z in 𝓝 r, ‖P.derivative.eval r‖ / 2 < ‖P.derivative.eval z‖ :=
    (P.derivative.hasDerivAt r).continuousAt.norm.eventually
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hderiv)))
  have hev_Q : ∀ᶠ z in 𝓝 r, ‖Q.eval z‖ < ‖Q.eval r‖ + 1 :=
    (Q.hasDerivAt r).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖Q.eval r‖))
  rcases Metric.mem_nhds_iff.mp (hev_d.and hev_Q) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, (‖Q.eval r‖ + 1) / (‖P.derivative.eval r‖ / 2), by positivity, fun z hz ↦ ?_⟩
  rcases hball hz with ⟨hdz_gt, hQz_lt⟩
  have hdz_ne : P.derivative.eval z ≠ 0 := norm_ne_zero_iff.mp (hpos.trans hdz_gt).ne'
  have hpoly_eval : (z - r) * P.derivative.eval z - P.eval z = (z - r) ^ 2 * Q.eval z := by
    simpa only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] using congr_arg (eval z) hQ
  have hdiff : P.newtonMap z - r = ((z - r) ^ 2 * Q.eval z) / P.derivative.eval z := by
    rw [newtonMap_eq_sub_div_of_deriv_ne_zero hdz_ne, ← hpoly_eval]; field_simp [hdz_ne]; ring
  have hdiv_le : ‖Q.eval z‖ / ‖P.derivative.eval z‖ ≤
      (‖Q.eval r‖ + 1) / (‖P.derivative.eval r‖ / 2) :=
    div_le_div₀ (by positivity) hQz_lt.le hpos hdz_gt.le
  calc ‖P.newtonMap z - r‖
      = (‖Q.eval z‖ / ‖P.derivative.eval z‖) * ‖z - r‖ ^ 2 := by
        rw [hdiff, norm_div, norm_mul, norm_pow]; ring
    _ ≤ ((‖Q.eval r‖ + 1) / (‖P.derivative.eval r‖ / 2)) * ‖z - r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)

/-- Every simple root $r$ of $P \in \mathbb{K}[X]$ has an open ball neighborhood contained in
`Dynamics.attractingBasin` of `Polynomial.newtonMap`. -/
theorem exists_ball_subset_attractingBasin_newtonMap {P : 𝕜[X]} {r : 𝕜} (hr : P.eval r = 0)
    (hderiv : P.derivative.eval r ≠ 0) :
    ∃ δ > 0, Metric.ball r δ ⊆ Dynamics.attractingBasin P.newtonMap r := by
  rcases Dynamics.isSuperattractingFixedPt_iff.mp
      (isSuperattractingFixedPt_newtonMap hr hderiv) with ⟨hfix, hdiff, hderiv0⟩
  have hatt : Dynamics.IsAttractingFixedPt P.newtonMap r :=
    Dynamics.isAttractingFixedPt_iff.mpr ⟨hfix, hdiff, by rw [hderiv0, norm_zero]; norm_num⟩
  have hlt : ‖deriv P.newtonMap r‖ < (1 / 2 : ℝ) := by rw [hderiv0, norm_zero]; norm_num
  rcases hatt.exists_ball_mapsTo_and_norm_iterate_le hlt (by norm_num) with
    ⟨δ, hδ, _, _, _, hsub⟩
  exact ⟨δ, hδ, hsub⟩

/-- Over $\mathbb{C}$, the simple root $1$ of $X^2 - 1 \in \mathbb{C}[X]$ is a superattracting fixed
point of `Polynomial.newtonMap`. -/
theorem isSuperattractingFixedPt_newtonMap_X_sq_sub_one :
    Dynamics.IsSuperattractingFixedPt ((X ^ 2 - 1 : ℂ[X]).newtonMap) (1 : ℂ) := by
  refine isSuperattractingFixedPt_newtonMap (by simp) ?_
  simp only [derivative_sub, derivative_pow, derivative_X, derivative_one, mul_one, sub_zero,
    Nat.cast_ofNat, eval_mul, eval_pow, eval_X, one_pow]
  norm_num

end NewtonMapSuperattracting

end Polynomial

end
