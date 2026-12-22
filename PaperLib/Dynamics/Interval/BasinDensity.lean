module

public import PaperLib.Dynamics.Interval.NonpostcriticalHyperbolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Global Interval Attraction and Topological Density of Attracting Basins

This module establishes global finite-time trapping into an invariant interval $[a, b]$ and
topological density of open attracting basins for smooth one-dimensional maps on $\mathbb{R}$ with
negative Schwarzian derivative:

1. **Global attraction of invariant trapping intervals**: if $f : \mathbb{R} \to \mathbb{R}$ is
   continuous, preserves $[a, b]$, and satisfies $x < f(x) \le b$ on $(-\infty, a]$ and
   $a \le f(x) < x$ on $[b, \infty)$, then every forward orbit enters $[a, b]$ in finite time, and
   every periodic point lies in $[a, b]$.
2. **Topological density of attracting basins**: if $f : \mathbb{R} \to \mathbb{R}$ has negative
   Schwarzian on $\mathbb{R}$ and bounded displacement $|f(x) - x| \le M$, and $U \subseteq
   \mathbb{R}$ is a backward-invariant open basin containing all critical points of $f$ whose
   orbits eventually enter a set $V$ bounded away from $[a, b] \setminus U$, with
   $[a, b] \setminus U$ also bounded away from all forward critical orbits, then $U$ is dense in
   $\mathbb{R}$.

## Main declarations

- `Dynamics.orbit_enters_Icc`, `Dynamics.periodicPt_mem_Icc`: finite-time entry into an invariant
  trapping interval $[a, b]$ and containment of all periodic points in $[a, b]$.
- `Dynamics.HasNegSchwarzianOn.dense_basin`: topological density of the open basin $U$ in
  $\mathbb{R}$.

## References

* Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios
  Piliouras, *Interval maps mimicking circle rotations*, arXiv:2411.01495 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology Set

namespace Dynamics

section GlobalAttraction

private lemma orbit_enters_Icc_of_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b) (x : ℝ) (hx : x ≤ a) :
    ∃ N : ℕ, ∀ m ≥ N, f^[m] x ∈ Set.Icc a b := by
  by_cases hit : ∃ m₀ : ℕ, f^[m₀] x ∈ Set.Icc a b
  · obtain ⟨m₀, hm₀⟩ := hit
    refine ⟨m₀, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply]
    exact hmaps.iterate k hm₀
  · exfalso
    have hlt_a : ∀ m : ℕ, f^[m] x < a := by
      intro m
      induction m with
      | zero =>
        rw [Function.iterate_zero_apply]
        by_contra! hax
        have h1 := hleft x hx
        exact hit ⟨1, by simpa using ⟨hax.trans h1.1.le, h1.2⟩⟩
      | succ m ih =>
        by_contra! hax
        have h1 := (hleft (f^[m] x) ih.le).2
        rw [← Function.iterate_succ_apply' f m x] at h1
        exact hit ⟨m + 1, hax, h1⟩
    have hmono : Monotone (fun m : ℕ ↦ f^[m] x) :=
      (strictMono_nat_of_lt_succ fun m ↦ by
        simpa only [Function.iterate_succ_apply'] using (hleft (f^[m] x) (hlt_a m).le).1).monotone
    have hbdd : BddAbove (Set.range (fun m : ℕ ↦ f^[m] x)) :=
      ⟨a, by rintro _ ⟨m, rfl⟩; exact (hlt_a m).le⟩
    let L := ⨆ m : ℕ, f^[m] x
    have htend : Tendsto (fun m : ℕ ↦ f^[m] x) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmono hbdd
    have htend_succ : Tendsto (fun m : ℕ ↦ f^[m + 1] x) atTop (𝓝 (f L)) :=
      (hf.continuousAt.tendsto.comp htend).congr fun m ↦ (Function.iterate_succ_apply' f m x).symm
    have hL_fix : f L = L :=
      tendsto_nhds_unique htend_succ ((tendsto_add_atTop_iff_nat 1).mpr htend)
    have hL_le : L ≤ a := ciSup_le fun m ↦ (hlt_a m).le
    linarith [(hleft L hL_le).1]

/-- Finite-time entry into an invariant trapping interval $[a, b]$: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous, preserves $[a, b]$, and satisfies $x < f(x) \le b$ on $(-\infty, a]$
and $a \le f(x) < x$ on $[b, \infty)$, then every forward orbit enters $[a, b]$. -/
theorem orbit_enters_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b)
    (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x) (x : ℝ) :
    ∃ N : ℕ, ∀ m ≥ N, f^[m] x ∈ Set.Icc a b := by
  rcases le_or_gt x a with hxa | hax
  · exact orbit_enters_Icc_of_le hf hmaps hleft x hxa
  · rcases le_or_gt x b with hxb | hbx
    · exact ⟨0, fun m _ ↦ hmaps.iterate m ⟨hax.le, hxb⟩⟩
    · let f' : ℝ → ℝ := fun y ↦ -f (-y)
      have hf' : Continuous f' := continuous_neg.comp (hf.comp continuous_neg)
      have hmaps' : Set.MapsTo f' (Set.Icc (-b) (-a)) (Set.Icc (-b) (-a)) := fun y hy ↦ by
        have hy' : -y ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hfy := hmaps hy'
        dsimp [f']
        exact ⟨by linarith [hfy.2], by linarith [hfy.1]⟩
      have hleft' : ∀ y ≤ -b, y < f' y ∧ f' y ≤ -a := fun y hy ↦ by
        have hy' : -y ≥ b := by linarith
        obtain ⟨h1, h2⟩ := hright (-y) hy'
        dsimp [f']
        exact ⟨by linarith, by linarith⟩
      obtain ⟨N, hN⟩ := orbit_enters_Icc_of_le hf' hmaps' hleft' (-x) (by linarith)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hm' := hN m hm
      rw [show f'^[m] (-x) = -f^[m] (-(-x)) from iterate_conj_neg f m (-x), neg_neg] at hm'
      exact ⟨by linarith [hm'.2], by linarith [hm'.1]⟩

/-- Every periodic point of a map satisfying the hypotheses of `Dynamics.orbit_enters_Icc` lies in
$[a, b]$. -/
theorem periodicPt_mem_Icc {f : ℝ → ℝ} {a b q : ℝ} {s : ℕ}
    (hf : Continuous f)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b)
    (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (hs : 1 ≤ s) (hq : f^[s] q = q) :
    q ∈ Set.Icc a b := by
  obtain ⟨N, hN⟩ := orbit_enters_Icc hf hmaps hleft hright q
  have hfix_mul : ∀ k : ℕ, f^[k * s] q = q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hq]
  have hle : N ≤ N * s := Nat.le_mul_of_pos_right N hs
  simpa [hfix_mul N] using hN (N * s) hle

private lemma iterate_mem_Icc_min_max {f : ℝ → ℝ} {a b : ℝ}
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b)
    (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (x : ℝ) : ∀ m : ℕ, min a x ≤ f^[m] x ∧ f^[m] x ≤ max b x
  | 0 => ⟨min_le_right a x, le_max_right b x⟩
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨ih1, ih2⟩ := iterate_mem_Icc_min_max hmaps hleft hright x m
    set y := f^[m] x
    rcases le_or_gt y a with hya | hay
    · obtain ⟨h1, h2⟩ := hleft y hya
      exact ⟨ih1.trans h1.le, h2.trans (le_max_left b x)⟩
    · rcases le_or_gt y b with hyb | hby
      · obtain ⟨h1, h2⟩ := hmaps ⟨hay.le, hyb⟩
        exact ⟨(min_le_left a x).trans h1, h2.trans (le_max_left b x)⟩
      · obtain ⟨h1, h2⟩ := hright y hby.le
        exact ⟨(min_le_left a x).trans h1, h2.le.trans ih2⟩

end GlobalAttraction

section BasinDensity

/-- If $|f(x) - x| \le M$ for all $x \in \mathbb{R}$, then $f^{[m]}(x) \to -\infty$ as
$x \to -\infty$. -/
theorem tendsto_iterate_atBot_of_disp {f : ℝ → ℝ} {M : ℝ}
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M) (m : ℕ) :
    Tendsto (f^[m]) atBot atBot := by
  refine tendsto_atBot_mono' atBot (Eventually.of_forall fun x ↦ ?_)
    (tendsto_atBot_add_const_right atBot (m * M) tendsto_id)
  have h := (abs_le.mp (iterate_disp_bound hbdd m x)).2
  simp only [id_eq]
  linarith

/-- If $|f(x) - x| \le M$ for all $x \in \mathbb{R}$, then $f^{[m]}(x) \to +\infty$ as
$x \to +\infty$. -/
theorem tendsto_iterate_atTop_of_disp {f : ℝ → ℝ} {M : ℝ}
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M) (m : ℕ) :
    Tendsto (f^[m]) atTop atTop := by
  refine tendsto_atTop_mono' atTop (Eventually.of_forall fun x ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-(m * M)) tendsto_id)
  have h := (abs_le.mp (iterate_disp_bound hbdd m x)).1
  simp only [id_eq]
  linarith

/-- Backward invariance $f^{-1}(U) \subseteq U$ preserves non-membership under forward
iteration. -/
theorem not_mem_U_iterate {f : ℝ → ℝ} {U : Set ℝ} (hU_bwd : f ⁻¹' U ⊆ U) :
    ∀ (m : ℕ) {x : ℝ}, x ∉ U → f^[m] x ∉ U
  | 0, _, hx => hx
  | m + 1, x, hx => fun hmem ↦ by
    rw [Function.iterate_succ_apply'] at hmem
    exact not_mem_U_iterate hU_bwd m hx (hU_bwd hmem)

/-- If $f^{-1}(U) \subseteq U$ and $U$ contains all critical points of $f$, then no point outside
$U$ is a critical point of $f^{[m]}$. -/
theorem crit_iterate_not_mem_U {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hU_bwd : f ⁻¹' U ⊆ U)
    (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    {x : ℝ} (hx : x ∉ U) (m : ℕ) :
    deriv (f^[m]) x ≠ 0 := fun hcd ↦ by
  obtain ⟨j, _, hfc⟩ := iterate_crit_back hf m x hcd
  exact not_mem_U_iterate hU_bwd j hx (hcrit_U (f^[j] x) hfc)

/-- A $C^1$ map $\varphi : \mathbb{R} \to \mathbb{R}$ with nonvanishing derivative on $[A, B]$
($A < B$) is either strictly increasing or strictly decreasing on $[A, B]$. -/
theorem strictMono_or_anti_on_of_deriv_ne_zero {φ : ℝ → ℝ} {A B : ℝ}
    (hAB : A < B) (hcont : Continuous φ) (hcont_d : Continuous (deriv φ))
    (hnc : ∀ x ∈ Set.Icc A B, deriv φ x ≠ 0) :
    StrictMonoOn φ (Set.Icc A B) ∨ StrictAntiOn φ (Set.Icc A B) := by
  have hA_mem : A ∈ Set.Icc A B := Set.left_mem_Icc.mpr hAB.le
  rcases lt_or_gt_of_ne (hnc A hA_mem) with hneg | hpos
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc A B) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    by_contra! hge
    obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc hx.1.le hcont_d.continuousOn ⟨hneg.le, hge⟩
    exact hnc z ⟨hz.1, hz.2.trans hx.2.le⟩ hzd
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc A B) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    by_contra! hle
    obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc' hx.1.le hcont_d.continuousOn ⟨hle, hpos.le⟩
    exact hnc z ⟨hz.1, hz.2.trans hx.2.le⟩ hzd

private lemma image_Ioo_eq_of_strictMono_or_anti {φ : ℝ → ℝ} {A B : ℝ}
    (hAB : A < B) (hcont : ContinuousOn φ (Set.Icc A B))
    (hmono : StrictMonoOn φ (Set.Icc A B) ∨ StrictAntiOn φ (Set.Icc A B)) :
    ∃ u v : ℝ, u < v ∧ φ '' Set.Ioo A B = Set.Ioo u v ∧ v - u = |φ B - φ A| := by
  have hA : A ∈ Set.Icc A B := Set.left_mem_Icc.mpr hAB.le
  have hB : B ∈ Set.Icc A B := Set.right_mem_Icc.mpr hAB.le
  rcases hmono with hsm | hsa
  · refine ⟨φ A, φ B, hsm hA hB hAB, Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hsm hA ⟨hx.1.le, hx.2.le⟩ hx.1, hsm ⟨hx.1.le, hx.2.le⟩ hB hx.2⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hAB.le hcont hy
      exact ⟨x, hx, rfl⟩
    · rw [abs_of_pos (sub_pos.mpr (hsm hA hB hAB))]
  · refine ⟨φ B, φ A, hsa hA hB hAB, Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hsa ⟨hx.1.le, hx.2.le⟩ hB hx.2, hsa hA ⟨hx.1.le, hx.2.le⟩ hx.1⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo' hAB.le hcont hy
      exact ⟨x, hx, rfl⟩
    · rw [abs_of_neg (sub_neg.mpr (hsa hA hB hAB)), neg_sub]

/-- Image of a closed interval $[A, B]$ under a continuous strictly monotone or strictly antitone
map. -/
theorem image_Icc_eq_of_strictMono_or_anti {φ : ℝ → ℝ} {A B : ℝ}
    (hAB : A ≤ B) (hcont : ContinuousOn φ (Set.Icc A B))
    (hmono : StrictMonoOn φ (Set.Icc A B) ∨ StrictAntiOn φ (Set.Icc A B)) :
    φ '' Set.Icc A B = Set.Icc (min (φ A) (φ B)) (max (φ A) (φ B)) := by
  have hA : A ∈ Set.Icc A B := Set.left_mem_Icc.mpr hAB
  have hB : B ∈ Set.Icc A B := Set.right_mem_Icc.mpr hAB
  rcases hmono with hsm | hsa
  · have hle : φ A ≤ φ B := hsm.monotoneOn hA hB hAB
    rw [min_eq_left hle, max_eq_right hle]
    exact Set.Subset.antisymm
      (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ ⟨hsm.monotoneOn hA hx hx.1, hsm.monotoneOn hx hB hx.2⟩)
      (fun y hy ↦ intermediate_value_Icc hAB hcont hy)
  · have hle : φ B ≤ φ A := hsa.antitoneOn hA hB hAB
    rw [min_eq_right hle, max_eq_left hle]
    exact Set.Subset.antisymm
      (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ ⟨hsa.antitoneOn hx hB hx.2, hsa.antitoneOn hA hx hx.1⟩)
      (fun y hy ↦ intermediate_value_Icc' hAB hcont hy)

private lemma isPreconnected_iUnion_of_chain {U_seq : ℕ → Set ℝ}
    (hconn : ∀ k : ℕ, IsPreconnected (U_seq k))
    (hinter : ∀ k : ℕ, (U_seq k ∩ U_seq (k + 1)).Nonempty) :
    IsPreconnected (⋃ k : ℕ, U_seq k) := by
  have hprefix : ∀ K : ℕ, IsPreconnected (⋃ m ≤ K, U_seq m) := by
    intro K
    induction K with
    | zero => simpa using hconn 0
    | succ K ih =>
      have heq : (⋃ m ≤ K + 1, U_seq m) = (⋃ m ≤ K, U_seq m) ∪ U_seq (K + 1) := by
        ext x; simp [Nat.le_succ_iff, or_and_right, exists_or]
      rw [heq]
      obtain ⟨w, hwk, hwk1⟩ := hinter K
      exact ih.union' ⟨w, Set.mem_biUnion (s := Set.Iic K) (Nat.le_refl K) hwk, hwk1⟩
        (hconn (K + 1))
  rintro u v hu hv hsub ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  rw [Set.mem_iUnion] at ha hb
  obtain ⟨i, hai⟩ := ha
  obtain ⟨j, hbj⟩ := hb
  obtain ⟨w, hw_pre, hw_uv⟩ := hprefix (max i j) u v hu hv
    (Set.Subset.trans (Set.iUnion₂_subset fun m _ ↦ Set.subset_iUnion U_seq m) hsub)
    ⟨a, Set.mem_biUnion (s := Set.Iic (max i j)) (le_max_left i j) hai, hau⟩
    ⟨b, Set.mem_biUnion (s := Set.Iic (max i j)) (le_max_right i j) hbj, hbv⟩
  rw [Set.mem_iUnion₂] at hw_pre
  obtain ⟨m, _, hwm⟩ := hw_pre
  exact ⟨w, Set.mem_iUnion.mpr ⟨m, hwm⟩, hw_uv⟩

private lemma abs_sub_add_of_between {φ : ℝ → ℝ} {a b x y z : ℝ}
    (hmono : StrictMonoOn φ (Set.Icc a b) ∨ StrictAntiOn φ (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b)
    (hxy : x < y) (hyz : y < z) :
    |φ z - φ x| = |φ y - φ x| + |φ z - φ y| := by
  rcases hmono with hsm | hsa
  · have h1 : φ x < φ y := hsm hx hy hxy
    have h2 : φ y < φ z := hsm hy hz hyz
    rw [abs_of_pos (sub_pos.mpr (h1.trans h2)), abs_of_pos (sub_pos.mpr h1),
      abs_of_pos (sub_pos.mpr h2)]
    ring
  · have h1 : φ y < φ x := hsa hx hy hxy
    have h2 : φ z < φ y := hsa hy hz hyz
    rw [abs_of_neg (sub_neg.mpr (h2.trans h1)), abs_of_neg (sub_neg.mpr h1),
      abs_of_neg (sub_neg.mpr h2)]
    ring

private lemma absCrossRatio_blowup_bound {d₀ u₁ u₂ u₃ u₄ : ℝ} (hd₀ : 0 < d₀)
    (hsum1 : |u₃ - u₁| = |u₂ - u₁| + |u₃ - u₂|)
    (hsum2 : |u₄ - u₂| = |u₃ - u₂| + |u₄ - u₃|)
    (hmid : |u₃ - u₂| ≤ |u₄ - u₃|)
    (hleft : d₀ / 2 ≤ |u₃ - u₁|)
    (hI_pos : 0 < |u₄ - u₂|) (hI_lt : |u₄ - u₂| < d₀ / 2) :
    absCrossRatio u₁ u₂ u₃ u₄ ≤ 2 + 4 * |u₄ - u₂| / d₀ := by
  set I_M := |u₄ - u₂|
  have h32_le : |u₃ - u₂| ≤ I_M / 2 := by linarith
  have h43_ge : I_M / 2 ≤ |u₄ - u₃| := by linarith
  have h43_pos : 0 < |u₄ - u₃| := (half_pos hI_pos).trans_le h43_ge
  have h21_gt : d₀ / 4 < |u₂ - u₁| := by linarith
  have h21_pos : 0 < |u₂ - u₁| := (by positivity : 0 < d₀ / 4).trans h21_gt
  have hfac1 : |u₃ - u₁| / |u₂ - u₁| ≤ 1 + 2 * I_M / d₀ := by
    rw [hsum1, add_div, div_self h21_pos.ne']
    have hdiv : |u₃ - u₂| / |u₂ - u₁| ≤ 2 * I_M / d₀ := by
      rw [div_le_div_iff₀ h21_pos hd₀]
      calc |u₃ - u₂| * d₀ ≤ (I_M / 2) * d₀ := mul_le_mul_of_nonneg_right h32_le hd₀.le
        _ = 2 * I_M * (d₀ / 4) := by ring
        _ ≤ 2 * I_M * |u₂ - u₁| := mul_le_mul_of_nonneg_left h21_gt.le (by positivity)
    linarith
  have hfac2 : I_M / |u₄ - u₃| ≤ 2 := by
    rw [div_le_iff₀ h43_pos]
    linarith
  rw [absCrossRatio_def, ← div_mul_div_comm]
  calc (|u₃ - u₁| / |u₂ - u₁|) * (I_M / |u₄ - u₃|)
      ≤ (1 + 2 * I_M / d₀) * 2 := mul_le_mul hfac1 hfac2 (div_nonneg hI_pos.le h43_pos.le)
        (by linarith [div_nonneg (by positivity : 0 ≤ 2 * I_M) hd₀.le])
    _ = 2 + 4 * I_M / d₀ := by ring

private lemma exists_crit_iterate_lt
    {f : ℝ → ℝ} {a b M d₀ a₀ b₀ : ℝ} {U : Set ℝ}
    (hf : HasNegSchwarzianOn f Set.univ)
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b) (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (hU_open : IsOpen U) (hU_bwd : f ⁻¹' U ⊆ U)
    (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hd₀ : 0 < d₀)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ m : ℕ, 1 ≤ m → d₀ ≤ |f^[m] c - y|)
    (hab₀ : a₀ < b₀) (hdisj : Set.Ioo a₀ b₀ ∩ U = ∅) :
    ∃ w < a₀ + (b₀ - a₀) / 4, ∃ m : ℕ, deriv (f^[m]) w = 0 := by
  let a₁ : ℝ := a₀ + (b₀ - a₀) / 4
  let b₁ : ℝ := b₀ - (b₀ - a₀) / 4
  have ha₀a₁ : a₀ < a₁ := by dsimp [a₁]; linarith
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁b₀ : b₁ < b₀ := by dsimp [b₁]; linarith
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_f : ∀ x, DifferentiableAt ℝ f x :=
    fun x ↦ (hf.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_iter : ∀ m : ℕ, Continuous (f^[m]) := fun m ↦ hcont_f.iterate m
  have hdiff_iter : ∀ m : ℕ, Differentiable ℝ (f^[m]) :=
    fun m x ↦ iterate_differentiableAt hdiff_f m x
  have hcont_diter : ∀ m : ℕ, Continuous (deriv (f^[m])) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [continuous_const]
    · have hm_iter := hf.iterate (Set.mapsTo_univ _ _) hm
      exact continuous_iff_continuousAt.mpr fun x ↦
        (((hm_iter.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
          (by norm_num)).continuousAt
  have hIcc_not_U : ∀ x ∈ Set.Icc a₁ b₁, x ∉ U := fun x hx hxU ↦
    (Set.eq_empty_iff_forall_notMem.mp hdisj x) ⟨⟨ha₀a₁.trans_le hx.1, hx.2.trans_lt hb₁b₀⟩, hxU⟩
  have hIcc_nc : ∀ x ∈ Set.Icc a₁ b₁, ∀ m : ℕ, deriv (f^[m]) x ≠ 0 :=
    fun x hx m ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U (hIcc_not_U x hx) m
  by_contra! hSL_empty
  have hnc_le : ∀ w ≤ b₁, ∀ m : ℕ, deriv (f^[m]) w ≠ 0 := fun w hw m ↦ by
    rcases lt_or_ge w a₁ with hwa | haw
    · exact hSL_empty w hwa m
    · exact hIcc_nc w ⟨haw, hw⟩ m
  obtain ⟨c_crit, hc_crit⟩ := hf.exists_crit_of_bdd_disp hbdd
  have hb₁_lt_c : b₁ < c_crit := by
    by_contra! hle
    exact hnc_le c_crit hle 1 (by simpa using hc_crit)
  let C_ab : Set ℝ := {c : ℝ | b₁ ≤ c ∧ deriv f c = 0}
  have hCab_closed : IsClosed C_ab :=
    isClosed_Ici.inter (isClosed_singleton.preimage (hcont_diter 1))
  have hCab_bdd : BddBelow C_ab := ⟨b₁, fun _ hc ↦ hc.1⟩
  let c_star : ℝ := sInf C_ab
  have hcstar_mem : c_star ∈ C_ab := hCab_closed.csInf_mem ⟨c_crit, hb₁_lt_c.le, hc_crit⟩ hCab_bdd
  have hb₁_lt_star : b₁ < c_star := lt_of_le_of_ne hcstar_mem.1 (fun heq ↦
    hnc_le b₁ le_rfl 1 (by simpa [← heq] using hcstar_mem.2))
  have hnc_star : ∀ w < c_star, deriv f w ≠ 0 := fun w hw hwd ↦ by
    rcases le_or_gt b₁ w with hbw | hwb
    · have hle : c_star ≤ w := csInf_le hCab_bdd ⟨hbw, hwd⟩
      linarith
    · exact hnc_le w hwb.le 1 (by simpa using hwd)
  have hiter_lt_star : ∀ m : ℕ, f^[m] b₁ < c_star := fun m ↦ by
    by_contra! hle
    obtain ⟨w₀, hw₀, hw₀b⟩ := ((tendsto_atBot.mp (tendsto_iterate_atBot_of_disp hbdd m) c_star).and
      (eventually_le_atBot b₁)).exists
    change f^[m] w₀ ≤ c_star at hw₀
    change w₀ ≤ b₁ at hw₀b
    obtain ⟨w, hw, hwf⟩ := intermediate_value_Icc hw₀b (hcont_iter m).continuousOn ⟨hw₀, hle⟩
    have hcd : deriv (f^[m + 1]) w = 0 := by
      rw [Function.iterate_succ', deriv_comp w (hdiff_f (f^[m] w)) (hdiff_iter m w), hwf,
        hcstar_mem.2, zero_mul]
    exact hnc_le w hw.2 (m + 1) hcd
  have hpos_star : ∀ w < c_star, 0 < deriv f w := by
    obtain ⟨w₁, hw₁, hw₁b⟩ := ((tendsto_atBot.mp (tendsto_iterate_atBot_of_disp hbdd 1)
      (f b₁ - 1)).and (eventually_lt_atBot b₁)).exists
    obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope f hw₁b hcont_f.continuousOn
      (fun x _ ↦ (hdiff_f x).differentiableWithinAt)
    have hξ_lt : ξ < c_star := hξ.2.trans hb₁_lt_star
    have hξ_pos : 0 < deriv f ξ := by
      rw [hξd]
      exact div_pos (by simp only [Function.iterate_one] at hw₁; linarith) (sub_pos.mpr hw₁b)
    intro w hw
    by_contra! hle
    rcases le_total w ξ with hwξ | hξw
    · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc hwξ (hcont_diter 1).continuousOn
        ⟨by simpa using hle, by simpa using hξ_pos.le⟩
      exact hnc_star z (hz.2.trans_lt hξ_lt) (by simpa using hzd)
    · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc' hξw (hcont_diter 1).continuousOn
        ⟨by simpa using hle, by simpa using hξ_pos.le⟩
      exact hnc_star z (hz.2.trans_lt hw) (by simpa using hzd)
  have hstrict_f : StrictMonoOn f (Set.Iic c_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic c_star) hcont_f.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    exact hpos_star x hx
  have hnot_id : ¬ ∀ x ∈ Set.Ioo a₁ b₁, f x = x := by
    intro hid
    let xm := (a₁ + b₁) / 2
    have hxm_mem : xm ∈ Set.Ioo a₁ b₁ := ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
    have hev : f =ᶠ[𝓝 xm] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a₁ b₁, isOpen_Ioo.mem_nhds hxm_mem, hid⟩
    have hdxm : deriv f xm = 1 := by simp [hev.deriv_eq]
    have hxm_not_U : xm ∉ U := hIcc_not_U xm ⟨hxm_mem.1.le, hxm_mem.2.le⟩
    have h1lt := hf.one_lt_abs_deriv_iterate_of_not_postcritical hbdd le_rfl
      (by simpa using hid xm hxm_mem)
      (fun k h ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U
        (not_mem_U_iterate hU_bwd k hxm_not_U) 1 (by simpa using h))
      hd₀ (fun c hc m hm ↦ hKcrit_sep xm
        ⟨periodicPt_mem_Icc hcont_f hmaps hleft hright le_rfl (by simpa using hid xm hxm_mem),
         hxm_not_U⟩ c hc m hm)
    simp [hdxm] at h1lt
  push Not at hnot_id
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnot_id
  have hx₀_not_U : x₀ ∉ U := hIcc_not_U x₀ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩
  have horb_lt : ∀ m : ℕ, f^[m] x₀ < c_star := fun m ↦ by
    have hpos_m : ∀ w ≤ b₁, 0 < deriv (f^[m]) w := fun w hw ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨w₁, hw₁, hw₁b⟩ := ((tendsto_atBot.mp (tendsto_iterate_atBot_of_disp hbdd m)
          (f^[m] b₁ - 1)).and (eventually_lt_atBot b₁)).exists
        obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (f^[m]) hw₁b (hcont_iter m).continuousOn
          (fun x _ ↦ (hdiff_iter m x).differentiableWithinAt)
        have hξ_pos : 0 < deriv (f^[m]) ξ := by
          rw [hξd]
          exact div_pos (by linarith) (sub_pos.mpr hw₁b)
        by_contra! hle
        rcases le_total w ξ with hwξ | hξw
        · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc hwξ (hcont_diter m).continuousOn
            ⟨hle, hξ_pos.le⟩
          exact hnc_le z (hz.2.trans hξ.2.le) m hzd
        · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc' hξw (hcont_diter m).continuousOn
            ⟨hle, hξ_pos.le⟩
          exact hnc_le z (hz.2.trans hw) m hzd
    have hstrict_m : StrictMonoOn (f^[m]) (Set.Iic b₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic b₁) (hcont_iter m).continuousOn fun x hx ↦ ?_
      rw [interior_Iic] at hx
      exact hpos_m x hx.le
    exact (hstrict_m hx₀_mem.2.le le_rfl hx₀_mem.2).trans (hiter_lt_star m)
  obtain ⟨K₀, hK₀⟩ := orbit_enters_Icc hcont_f hmaps hleft hright x₀
  have hK_mem : ∀ m ≥ K₀, f^[m] x₀ ∈ Set.Icc a b \ U := fun m hm ↦
    ⟨hK₀ m hm, not_mem_U_iterate hU_bwd m hx₀_not_U⟩
  have hmono_or_anti : StrictMono (fun m : ℕ ↦ f^[m] x₀) ∨ StrictAnti (fun m : ℕ ↦ f^[m] x₀) := by
    rcases lt_or_gt_of_ne hx₀_ne.symm with hlt | hgt
    · left
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      induction m with
      | zero => simpa using hlt
      | succ m ih =>
        simpa only [Function.iterate_succ_apply'] using
          hstrict_f (horb_lt m).le (horb_lt (m + 1)).le ih
    · right
      refine strictAnti_nat_of_succ_lt fun m ↦ ?_
      induction m with
      | zero => simpa using hgt
      | succ m ih =>
        simpa only [Function.iterate_succ_apply'] using
          hstrict_f (horb_lt (m + 1)).le (horb_lt m).le ih
  have hbdd_above : BddAbove (Set.range (fun m : ℕ ↦ f^[m] x₀)) :=
    ⟨c_star, by rintro _ ⟨m, rfl⟩; exact (horb_lt m).le⟩
  have hbdd_below : BddBelow (Set.range (fun m : ℕ ↦ f^[m] x₀)) := by
    refine ⟨min 0 a - ∑ i ∈ Finset.range K₀, |f^[i] x₀| - 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rcases le_or_gt K₀ m with hm | hm
    · have h1 := (hK₀ m hm).1
      have h2 : 0 ≤ ∑ i ∈ Finset.range K₀, |f^[i] x₀| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [min_le_right 0 a]
    · have hs := Finset.single_le_sum (f := fun i ↦ |f^[i] x₀|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hm)
      linarith [neg_abs_le (f^[m] x₀), min_le_left 0 a]
  obtain ⟨q, htend⟩ : ∃ q : ℝ, Tendsto (fun m : ℕ ↦ f^[m] x₀) atTop (𝓝 q) := by
    rcases hmono_or_anti with hsm | hsa
    · exact ⟨_, tendsto_atTop_ciSup hsm.monotone hbdd_above⟩
    · exact ⟨_, tendsto_atTop_ciInf hsa.antitone hbdd_below⟩
  have hq_fix : f q = q := by
    have ht1 : Tendsto (fun m : ℕ ↦ f^[m + 1] x₀) atTop (𝓝 (f q)) := by
      simpa only [Function.iterate_succ_apply', Function.comp_def] using
        hcont_f.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique ht1 ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have hq_K : q ∈ Set.Icc a b \ U :=
    (isClosed_Icc.sdiff hU_open).mem_of_tendsto htend (eventually_atTop.mpr ⟨K₀, hK_mem⟩)
  have hq_le_star : q ≤ c_star := le_of_tendsto htend (Eventually.of_forall fun m ↦ (horb_lt m).le)
  have hq_lt_star : q < c_star := lt_of_le_of_ne hq_le_star (fun heq ↦ by
    subst heq
    exact hq_K.2 (hcrit_U c_star hcstar_mem.2))
  have hdq_le : deriv f q ≤ 1 := by
    have hle_seq : ∀ m : ℕ, ∃ ξ_m : ℝ,
        dist ξ_m q ≤ dist (f^[m] x₀) q ∧ deriv f ξ_m ≤ 1 := by
      intro m
      rcases hmono_or_anti with hsm | hsa
      · have hsucc_le : f^[m + 1] x₀ ≤ q :=
          ge_of_tendsto htend (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hsm.monotone hk⟩)
        have hlt_m : f^[m] x₀ < q := lt_of_lt_of_le (hsm (Nat.lt_succ_self m)) hsucc_le
        obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope f hlt_m hcont_f.continuousOn
          (fun x _ ↦ (hdiff_f x).differentiableWithinAt)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2),
            abs_of_neg (sub_neg.mpr hlt_m)]
          linarith [hξ.1]
        · have hnum : f q - f (f^[m] x₀) = q - f^[m + 1] x₀ := by
            rw [← Function.iterate_succ_apply' f m x₀, hq_fix]
          rw [hξd, hnum, div_le_one (sub_pos.mpr hlt_m)]
          linarith [(hsm (Nat.lt_succ_self m)).le]
      · have hle_succ : q ≤ f^[m + 1] x₀ :=
          le_of_tendsto htend (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hsa.antitone hk⟩)
        have hlt_m : q < f^[m] x₀ := lt_of_le_of_lt hle_succ (hsa (Nat.lt_succ_self m))
        obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope f hlt_m hcont_f.continuousOn
          (fun x _ ↦ (hdiff_f x).differentiableWithinAt)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1),
            abs_of_pos (sub_pos.mpr hlt_m)]
          linarith [hξ.2]
        · have hnum : f (f^[m] x₀) - f q = f^[m + 1] x₀ - q := by
            rw [← Function.iterate_succ_apply' f m x₀, hq_fix]
          rw [hξd, hnum, div_le_one (sub_pos.mpr hlt_m)]
          linarith [(hsa (Nat.lt_succ_self m)).le]
    choose ξ hξ_dist hξ_le using hle_seq
    have htend_ξ : Tendsto ξ atTop (𝓝 q) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_dist_tendsto_zero.mp htend) (fun _ ↦ dist_nonneg) hξ_dist
    exact le_of_tendsto ((hcont_diter 1).continuousAt.tendsto.comp htend_ξ)
      (Eventually.of_forall hξ_le)
  have h1lt := hf.one_lt_abs_deriv_iterate_of_not_postcritical hbdd le_rfl
    (by simpa using hq_fix) (fun k h ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U
      (not_mem_U_iterate hU_bwd k hq_K.2) 1 (by simpa using h))
    hd₀ (fun c hc m hm ↦ hKcrit_sep q hq_K c hc m hm)
  rw [Function.iterate_one, abs_of_nonneg (hpos_star q hq_lt_star).le] at h1lt
  linarith

/-- **Topological density of the open basin**: if $f : \mathbb{R} \to \mathbb{R}$ has negative
Schwarzian on $\mathbb{R}$ and bounded displacement $|f(x) - x| \le M$, and $U \subseteq
\mathbb{R}$ is a backward-invariant open basin containing all critical points of $f$ whose
orbits eventually enter a set $V$ strictly separated from $K = [a, b] \setminus U$, with $K$ also
strictly separated from all forward critical orbits, then $U$ is dense in $\mathbb{R}$. -/
theorem HasNegSchwarzianOn.dense_basin
    {f : ℝ → ℝ} {a b M d₀ : ℝ} {U V : Set ℝ}
    (hf : HasNegSchwarzianOn f Set.univ)
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b) (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (hU_open : IsOpen U) (hU_bwd : f ⁻¹' U ⊆ U)
    (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hd₀ : 0 < d₀)
    (hU_enter : ∀ w ∈ U, ∃ N : ℕ, ∀ m ≥ N, f^[m] w ∈ V)
    (hKV_sep : ∀ y ∈ Set.Icc a b \ U, ∀ v ∈ V, d₀ ≤ |v - y|)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ m : ℕ, 1 ≤ m → d₀ ≤ |f^[m] c - y|) :
    Dense U := by
  refine dense_iff_inter_open.mpr fun W hW ⟨x_W, hx_W⟩ ↦ ?_
  obtain ⟨ε_W, hε_W, hball_W⟩ := Metric.isOpen_iff.mp hW x_W hx_W
  let a₀ : ℝ := x_W - ε_W / 2
  let b₀ : ℝ := x_W + ε_W / 2
  have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
  have hsub_W : Set.Ioo a₀ b₀ ⊆ W := fun y hy ↦ hball_W (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [a₀] at hy; linarith [hy.1], by dsimp [b₀] at hy; linarith [hy.2]⟩)
  suffices hne : (Set.Ioo a₀ b₀ ∩ U).Nonempty by
    obtain ⟨y, hy1, hy2⟩ := hne
    exact ⟨y, hsub_W hy1, hy2⟩
  by_contra! hdisj
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_f : ∀ x, DifferentiableAt ℝ f x :=
    fun x ↦ (hf.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_iter : ∀ m : ℕ, Continuous (f^[m]) := fun m ↦ hcont_f.iterate m
  have hdiff_iter : ∀ m : ℕ, Differentiable ℝ (f^[m]) :=
    fun m x ↦ iterate_differentiableAt hdiff_f m x
  have hcont_diter : ∀ m : ℕ, Continuous (deriv (f^[m])) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [continuous_const]
    · have hm_iter := hf.iterate (Set.mapsTo_univ _ _) hm
      exact continuous_iff_continuousAt.mpr fun x ↦
        (((hm_iter.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
          (by norm_num)).continuousAt
  let a₁ : ℝ := a₀ + (b₀ - a₀) / 4
  let b₁ : ℝ := b₀ - (b₀ - a₀) / 4
  let xm : ℝ := (a₁ + b₁) / 2
  have ha₀a₁ : a₀ < a₁ := by dsimp [a₁]; linarith
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁b₀ : b₁ < b₀ := by dsimp [b₁]; linarith
  have ha₁xm : a₁ < xm := by dsimp [xm]; linarith
  have hxmb₁ : xm < b₁ := by dsimp [xm]; linarith
  have hIcc_not_U : ∀ x ∈ Set.Icc a₁ b₁, x ∉ U := fun x hx hxU ↦
    (Set.eq_empty_iff_forall_notMem.mp hdisj x) ⟨⟨ha₀a₁.trans_le hx.1, hx.2.trans_lt hb₁b₀⟩, hxU⟩
  have hIcc_nc : ∀ x ∈ Set.Icc a₁ b₁, ∀ m : ℕ, deriv (f^[m]) x ≠ 0 :=
    fun x hx m ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U (hIcc_not_U x hx) m
  let S_L : Set ℝ := {w : ℝ | w < a₁ ∧ ∃ m : ℕ, deriv (f^[m]) w = 0}
  let S_R : Set ℝ := {w : ℝ | b₁ < w ∧ ∃ m : ℕ, deriv (f^[m]) w = 0}
  have hSL_ne : S_L.Nonempty :=
    exists_crit_iterate_lt hf hbdd hmaps hleft hright hU_open hU_bwd hcrit_U hd₀ hKcrit_sep
      hab₀ hdisj
  have hSR_ne : S_R.Nonempty := by
    let f' : ℝ → ℝ := fun x ↦ -f (-x)
    let U' : Set ℝ := {x : ℝ | -x ∈ U}
    have hf' : HasNegSchwarzianOn f' Set.univ := hasNegSchwarzianOn_conj_neg hf
    have hbdd' : ∀ x : ℝ, |f' x - x| ≤ M := fun x ↦ by
      have h1 := hbdd (-x)
      rwa [show f' x - x = -(f (-x) - (-x)) by dsimp [f']; ring, abs_neg]
    have hmaps' : Set.MapsTo f' (Set.Icc (-b) (-a)) (Set.Icc (-b) (-a)) := fun x hx ↦ by
      have hfx := hmaps (⟨by linarith [hx.2], by linarith [hx.1]⟩ : -x ∈ Set.Icc a b)
      dsimp [f']
      exact ⟨by linarith [hfx.2], by linarith [hfx.1]⟩
    have hleft' : ∀ x ≤ -b, x < f' x ∧ f' x ≤ -a := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hright (-x) (by linarith)
      dsimp [f']; exact ⟨by linarith, by linarith⟩
    have hright' : ∀ x ≥ -a, -b ≤ f' x ∧ f' x < x := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hleft (-x) (by linarith)
      dsimp [f']; exact ⟨by linarith, by linarith⟩
    have hU'_open : IsOpen U' := hU_open.preimage continuous_neg
    have hU'_bwd : f' ⁻¹' U' ⊆ U' := fun x hx ↦ by
      change -(-f (-x)) ∈ U at hx
      rw [neg_neg] at hx
      exact hU_bwd hx
    have hcrit_U' : ∀ c : ℝ, deriv f' c = 0 → c ∈ U' := fun c hc ↦ by
      rw [deriv_conj_neg c (hdiff_f (-c))] at hc
      exact hcrit_U (-c) hc
    have hKcrit_sep' : ∀ y ∈ Set.Icc (-b) (-a) \ U', ∀ c : ℝ, deriv f' c = 0 →
        ∀ m : ℕ, 1 ≤ m → d₀ ≤ |f'^[m] c - y| := by
      intro y hy c hc m hm
      rw [deriv_conj_neg c (hdiff_f (-c))] at hc
      rw [iterate_conj_neg f m c,
        show -f^[m] (-c) - y = -(f^[m] (-c) - (-y)) by ring, abs_neg]
      exact hKcrit_sep (-y) ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, hy.2⟩ (-c) hc m hm
    have hdisj' : Set.Ioo (-b₀) (-a₀) ∩ U' = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxU⟩ ↦
        (Set.eq_empty_iff_forall_notMem.mp hdisj) (-x)
          ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hxU⟩
    obtain ⟨w, hw, m, hwd⟩ := exists_crit_iterate_lt hf' hbdd' hmaps' hleft' hright'
      hU'_open hU'_bwd hcrit_U' hd₀ hKcrit_sep' (by linarith : -b₀ < -a₀) hdisj'
    have hbw : b₁ < -w := by dsimp [b₁]; linarith
    have hdiff_fm : DifferentiableAt ℝ (f^[m]) (-w) := hdiff_iter m (-w)
    have hdw_eq : deriv (f'^[m]) w = deriv (f^[m]) (-w) := by
      have hfn : f'^[m] = fun t : ℝ ↦ -f^[m] (-t) := funext (iterate_conj_neg f m)
      rw [hfn]
      exact deriv_conj_neg w hdiff_fm
    exact ⟨-w, hbw, m, hdw_eq ▸ hwd⟩
  have hSL_bdd : BddAbove S_L := ⟨a₁, fun _ hw ↦ hw.1.le⟩
  have hSR_bdd : BddBelow S_R := ⟨b₁, fun _ hw ↦ hw.1.le⟩
  let A : ℝ := sSup S_L
  let B : ℝ := sInf S_R
  have hA_le : A ≤ a₁ := csSup_le hSL_ne fun _ hw ↦ hw.1.le
  have hB_ge : b₁ ≤ B := le_csInf hSR_ne fun _ hw ↦ hw.1.le
  have hAB : A < B := hA_le.trans_lt (ha₁b₁.trans_le hB_ge)
  have hnc_AB : ∀ x ∈ Set.Ioo A B, ∀ m : ℕ, deriv (f^[m]) x ≠ 0 := by
    intro x hx m hcd
    rcases lt_trichotomy x a₁ with hxa | rfl | hax
    · have hle : x ≤ A := le_csSup hSL_bdd ⟨hxa, m, hcd⟩
      linarith [hx.1]
    · exact hIcc_nc a₁ (Set.left_mem_Icc.mpr ha₁b₁.le) m hcd
    · rcases le_or_gt x b₁ with hxb | hbx
      · exact hIcc_nc x ⟨hax.le, hxb⟩ m hcd
      · have hle : B ≤ x := csInf_le hSR_bdd ⟨hbx, m, hcd⟩
        linarith [hx.2]
  have hmono_AB : ∀ m : ℕ, StrictMonoOn (f^[m]) (Set.Icc A B) ∨
      StrictAntiOn (f^[m]) (Set.Icc A B) := fun m ↦ by
    rcases lt_or_gt_of_ne (hnc_AB xm ⟨hA_le.trans_lt ha₁xm, hxmb₁.trans_le hB_ge⟩ m) with
      hneg | hpos
    · right
      refine strictAntiOn_of_deriv_neg (convex_Icc A B) (hcont_iter m).continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      by_contra! hge
      rcases le_total x xm with hxxm | hxmx
      · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc' hxxm (hcont_diter m).continuousOn
          ⟨hneg.le, hge⟩
        exact hnc_AB z ⟨hx.1.trans_le hz.1, hz.2.trans_lt (hxmb₁.trans_le hB_ge)⟩ m hzd
      · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc hxmx (hcont_diter m).continuousOn
          ⟨hneg.le, hge⟩
        exact hnc_AB z ⟨(hA_le.trans_lt ha₁xm).trans_le hz.1, hz.2.trans_lt hx.2⟩ m hzd
    · left
      refine strictMonoOn_of_deriv_pos (convex_Icc A B) (hcont_iter m).continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      by_contra! hle
      rcases le_total x xm with hxxm | hxmx
      · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc hxxm (hcont_diter m).continuousOn
          ⟨hle, hpos.le⟩
        exact hnc_AB z ⟨hx.1.trans_le hz.1, hz.2.trans_lt (hxmb₁.trans_le hB_ge)⟩ m hzd
      · obtain ⟨z, hz, hzd⟩ := intermediate_value_Icc' hxmx (hcont_diter m).continuousOn
          ⟨hle, hpos.le⟩
        exact hnc_AB z ⟨(hA_le.trans_lt ha₁xm).trans_le hz.1, hz.2.trans_lt hx.2⟩ m hzd
  have hmono_a₁b₁ : ∀ m : ℕ, StrictMonoOn (f^[m]) (Set.Icc a₁ b₁) ∨
      StrictAntiOn (f^[m]) (Set.Icc a₁ b₁) := fun m ↦
    (hmono_AB m).imp (fun h ↦ h.mono (Set.Icc_subset_Icc hA_le hB_ge))
      (fun h ↦ h.mono (Set.Icc_subset_Icc hA_le hB_ge))
  have himg_open : ∀ m : ℕ, ∃ u_m v_m : ℝ, u_m < v_m ∧
      f^[m] '' Set.Ioo A B = Set.Ioo u_m v_m ∧ v_m - u_m = |f^[m] B - f^[m] A| :=
    fun m ↦ image_Ioo_eq_of_strictMono_or_anti hAB (hcont_iter m).continuousOn (hmono_AB m)
  have hdisj_iter : Pairwise fun p q : ℕ ↦
      Disjoint (f^[p] '' Set.Ioo A B) (f^[q] '' Set.Ioo A B) := by
    intro p q hpq
    wlog hlt_pq : p < q generalizing p q
    · exact (this (p := q) (q := p) hpq.symm (lt_of_le_of_ne (not_lt.mp hlt_pq) hpq.symm)).symm
    rw [Set.disjoint_iff]
    rintro y ⟨hy_p, hy_q⟩
    obtain ⟨s, hs_pos, rfl⟩ : ∃ s ≥ 1, q = p + s := ⟨q - p, Nat.sub_pos_of_lt hlt_pq, by omega⟩
    let g := f^[s]
    let U_seq : ℕ → Set ℝ := fun k ↦ f^[p + k * s] '' Set.Ioo A B
    have hU_succ : ∀ k : ℕ, U_seq (k + 1) = g '' U_seq k := fun k ↦ by
      dsimp [U_seq, g]
      rw [Nat.succ_mul, ← add_assoc, add_comm (p + k * s) s, Function.iterate_add,
        Set.image_comp]
    have hU_inter : ∀ k : ℕ, (U_seq k ∩ U_seq (k + 1)).Nonempty := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨y, by simpa [U_seq] using hy_p, by simpa [U_seq, add_comm p s] using hy_q⟩
      | succ k ih =>
        obtain ⟨w, hwk, hwk1⟩ := ih
        exact ⟨g w, hU_succ k ▸ Set.mem_image_of_mem g hwk,
          hU_succ (k + 1) ▸ Set.mem_image_of_mem g hwk1⟩
    let W' : Set ℝ := ⋃ k : ℕ, U_seq k
    have hW'_conn : IsPreconnected W' := isPreconnected_iUnion_of_chain (fun k ↦ by
      obtain ⟨u_k, v_k, _, heq, _⟩ := himg_open (p + k * s)
      dsimp [U_seq]
      rw [heq]
      exact isPreconnected_Ioo) hU_inter
    let h := f^[2 * s]
    have hcont_h : Continuous h := hcont_iter (2 * s)
    have hdiff_h : Differentiable ℝ h := hdiff_iter (2 * s)
    have hcont_dh : Continuous (deriv h) := hcont_diter (2 * s)
    have hmaps_W' : Set.MapsTo h W' W' := by
      rintro w hw
      rw [Set.mem_iUnion] at hw ⊢
      obtain ⟨k, x, hx, rfl⟩ := hw
      refine ⟨k + 2, x, hx, ?_⟩
      dsimp [h]
      rw [← Function.iterate_add_apply, show 2 * s + (p + k * s) = p + (k + 2) * s by ring]
    have hdg_ne : ∀ w ∈ W', deriv g w ≠ 0 := by
      rintro w hw hdw
      rw [Set.mem_iUnion] at hw
      obtain ⟨k, x, hx, rfl⟩ := hw
      have hcd : deriv (f^[p + (k + 1) * s]) x = 0 := by
        rw [show p + (k + 1) * s = s + (p + k * s) by ring, Function.iterate_add,
          deriv_comp x (hdiff_iter s (f^[p + k * s] x)) (hdiff_iter (p + k * s) x)]
        change deriv g (f^[p + k * s] x) * deriv (f^[p + k * s]) x = 0
        rw [hdw, zero_mul]
      exact hnc_AB x hx (p + (k + 1) * s) hcd
    have hdh_pos : ∀ w ∈ W', 0 < deriv h w := by
      have hdg_sign : (∀ w ∈ W', 0 < deriv g w) ∨ (∀ w ∈ W', deriv g w < 0) := by
        obtain ⟨w₀, hw₀⟩ : W'.Nonempty := ⟨f^[p] xm, Set.mem_iUnion.mpr
          ⟨0, xm, ⟨hA_le.trans_lt ha₁xm, hxmb₁.trans_le hB_ge⟩, by simp⟩⟩
        rcases lt_or_gt_of_ne (hdg_ne w₀ hw₀) with hneg | hpos
        · right
          intro w hw
          by_contra! hge
          obtain ⟨z, hz, hzd⟩ := hW'_conn.intermediate_value₂ hw₀ hw
            (hcont_diter s).continuousOn continuousOn_const hneg.le hge
          exact hdg_ne z hz hzd
        · left
          intro w hw
          by_contra! hle
          obtain ⟨z, hz, hzd⟩ := hW'_conn.intermediate_value₂ hw hw₀
            (hcont_diter s).continuousOn continuousOn_const hle hpos.le
          exact hdg_ne z hz hzd
      intro w hw
      have hgw : g w ∈ W' := by
        rw [Set.mem_iUnion] at hw ⊢
        obtain ⟨k, hw_k⟩ := hw
        exact ⟨k + 1, hU_succ k ▸ Set.mem_image_of_mem g hw_k⟩
      have hdh_eq : deriv h w = deriv g (g w) * deriv g w := by
        dsimp [h, g]
        rw [two_mul, Function.iterate_add,
          deriv_comp w (hdiff_iter s (f^[s] w)) (hdiff_iter s w)]
      rw [hdh_eq]
      rcases hdg_sign with hpos | hneg
      · exact mul_pos (hpos (g w) hgw) (hpos w hw)
      · exact mul_pos_of_neg_of_neg (hneg (g w) hgw) (hneg w hw)
    have hstrict_h : StrictMonoOn h W' :=
      strictMonoOn_of_deriv_pos hW'_conn.convex hcont_h.continuousOn fun w hw ↦
        hdh_pos w (interior_subset hw)
    obtain ⟨u'_p, v'_p, _, himg_p, _⟩ :=
      image_Ioo_eq_of_strictMono_or_anti ha₁b₁ (hcont_iter p).continuousOn (hmono_a₁b₁ p)
    let z₀ : ℝ := f^[p] xm
    have hz₀_in : z₀ ∈ Set.Ioo u'_p v'_p :=
      himg_p ▸ Set.mem_image_of_mem (f^[p]) ⟨ha₁xm, hxmb₁⟩
    have hz₀_W' : z₀ ∈ W' :=
      Set.mem_iUnion.mpr ⟨0, xm, ⟨hA_le.trans_lt ha₁xm, hxmb₁.trans_le hB_ge⟩, by simp [z₀]⟩
    have hz₀_not_U : z₀ ∉ U :=
      not_mem_U_iterate hU_bwd p (hIcc_not_U xm ⟨ha₁xm.le, hxmb₁.le⟩)
    obtain ⟨z₁, hz₁_W', hz₁_not_U, hz₁_ne⟩ :
        ∃ z₁ ∈ W', z₁ ∉ U ∧ h z₁ ≠ z₁ := by
      by_cases hfix0 : h z₀ = z₀
      · have h1lt := hf.one_lt_abs_deriv_iterate_of_not_postcritical hbdd (by omega : 1 ≤ 2 * s)
          (by simpa [h] using hfix0)
          (fun k hk ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U
            (not_mem_U_iterate hU_bwd k hz₀_not_U) 1 (by simpa using hk))
          hd₀ (fun c hc m hm ↦ hKcrit_sep z₀
            ⟨periodicPt_mem_Icc hcont_f hmaps hleft hright (by omega : 1 ≤ 2 * s)
              (by simpa [h] using hfix0), hz₀_not_U⟩ c hc m hm)
        change 1 < |deriv h z₀| at h1lt
        rw [abs_of_pos (hdh_pos z₀ hz₀_W')] at h1lt
        obtain ⟨δ₁, hδ₁, hslope_gt⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp
            ((hasDerivAt_iff_tendsto_slope.mp (hdiff_h z₀).hasDerivAt) (Ioi_mem_nhds h1lt)))
        let z₁ : ℝ := z₀ + min (δ₁ / 2) ((v'_p - z₀) / 2)
        have hz₀z₁ : z₀ < z₁ := by
          dsimp [z₁]
          linarith [lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hz₀_in.2))]
        have hz₁_in : z₁ ∈ Set.Ioo u'_p v'_p :=
          ⟨hz₀_in.1.trans hz₀z₁,
           by dsimp [z₁]; linarith [min_le_right (δ₁ / 2) ((v'_p - z₀) / 2)]⟩
        have hz₁_img : z₁ ∈ f^[p] '' Set.Ioo a₁ b₁ := himg_p ▸ hz₁_in
        obtain ⟨x₁, hx₁_in, hx₁_eq⟩ := hz₁_img
        have hx₁_W' : f^[p] x₁ ∈ W' := Set.mem_iUnion.mpr
          ⟨0, x₁, ⟨hA_le.trans_lt hx₁_in.1, hx₁_in.2.trans_le hB_ge⟩, by simp⟩
        have hx₁_not_U : f^[p] x₁ ∉ U :=
          not_mem_U_iterate hU_bwd p (hIcc_not_U x₁ ⟨hx₁_in.1.le, hx₁_in.2.le⟩)
        have hdist1 : dist (f^[p] x₁) z₀ < δ₁ := by
          rw [hx₁_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hz₀z₁)]
          dsimp [z₁]
          linarith [min_le_left (δ₁ / 2) ((v'_p - z₀) / 2)]
        have h1 : 1 < slope h z₀ (f^[p] x₁) := hslope_gt hdist1 (hx₁_eq ▸ hz₀z₁.ne')
        rw [slope_def_field, hfix0, hx₁_eq, one_lt_div (sub_pos.mpr hz₀z₁)] at h1
        exact ⟨f^[p] x₁, hx₁_W', hx₁_not_U, by rw [hx₁_eq]; linarith⟩
      · exact ⟨z₀, hz₀_W', hz₀_not_U, hfix0⟩
    have horb_W' : ∀ m : ℕ, h^[m] z₁ ∈ W' := fun m ↦ hmaps_W'.iterate m hz₁_W'
    have horb_not_U : ∀ m : ℕ, h^[m] z₁ ∉ U := fun m ↦ by
      dsimp [h]
      rw [← Function.iterate_mul]
      exact not_mem_U_iterate hU_bwd (2 * s * m) hz₁_not_U
    obtain ⟨N₀, hN₀⟩ := orbit_enters_Icc hcont_f hmaps hleft hright z₁
    have horb_Icc : ∀ m ≥ N₀, h^[m] z₁ ∈ Set.Icc a b := fun m hm ↦ by
      dsimp [h]
      rw [← Function.iterate_mul]
      exact hN₀ (2 * s * m) (hm.trans (Nat.le_mul_of_pos_left m (by omega)))
    have hK_mem : ∀ m ≥ N₀, h^[m] z₁ ∈ Set.Icc a b \ U := fun m hm ↦
      ⟨horb_Icc m hm, horb_not_U m⟩
    have hmono_or_anti_h : StrictMono (fun m : ℕ ↦ h^[m] z₁) ∨
        StrictAnti (fun m : ℕ ↦ h^[m] z₁) := by
      rcases lt_or_gt_of_ne hz₁_ne.symm with hlt | hgt
      · left
        refine strictMono_nat_of_lt_succ fun m ↦ ?_
        induction m with
        | zero => simpa using hlt
        | succ m ih =>
          simpa only [Function.iterate_succ_apply'] using
            hstrict_h (horb_W' m) (horb_W' (m + 1)) ih
      · right
        refine strictAnti_nat_of_succ_lt fun m ↦ ?_
        induction m with
        | zero => simpa using hgt
        | succ m ih =>
          simpa only [Function.iterate_succ_apply'] using
            hstrict_h (horb_W' (m + 1)) (horb_W' m) ih
    have hbdd_above_h : BddAbove (Set.range (fun m : ℕ ↦ h^[m] z₁)) := by
      refine ⟨max 0 b + ∑ i ∈ Finset.range N₀, |h^[i] z₁| + 1, ?_⟩
      rintro _ ⟨m, rfl⟩
      dsimp only
      rcases le_or_gt N₀ m with hm | hm
      · have h1 := (horb_Icc m hm).2
        have h2 : 0 ≤ ∑ i ∈ Finset.range N₀, |h^[i] z₁| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [le_max_right 0 b]
      · have hs := Finset.single_le_sum (f := fun i ↦ |h^[i] z₁|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hm)
        linarith [le_abs_self (h^[m] z₁), le_max_left 0 b]
    have hbdd_below_h : BddBelow (Set.range (fun m : ℕ ↦ h^[m] z₁)) := by
      refine ⟨min 0 a - ∑ i ∈ Finset.range N₀, |h^[i] z₁| - 1, ?_⟩
      rintro _ ⟨m, rfl⟩
      dsimp only
      rcases le_or_gt N₀ m with hm | hm
      · have h1 := (horb_Icc m hm).1
        have h2 : 0 ≤ ∑ i ∈ Finset.range N₀, |h^[i] z₁| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [min_le_right 0 a]
      · have hs := Finset.single_le_sum (f := fun i ↦ |h^[i] z₁|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hm)
        linarith [neg_abs_le (h^[m] z₁), min_le_left 0 a]
    obtain ⟨L, htend⟩ : ∃ L : ℝ, Tendsto (fun m : ℕ ↦ h^[m] z₁) atTop (𝓝 L) := by
      rcases hmono_or_anti_h with hsm | hsa
      · exact ⟨_, tendsto_atTop_ciSup hsm.monotone hbdd_above_h⟩
      · exact ⟨_, tendsto_atTop_ciInf hsa.antitone hbdd_below_h⟩
    have hL_fix : h L = L := by
      have ht1 : Tendsto (fun m : ℕ ↦ h^[m + 1] z₁) atTop (𝓝 (h L)) :=
        (hcont_h.continuousAt.tendsto.comp htend).congr fun m ↦
          (Function.iterate_succ_apply' h m z₁).symm
      exact tendsto_nhds_unique ht1 ((tendsto_add_atTop_iff_nat 1).mpr htend)
    have hL_K : L ∈ Set.Icc a b \ U :=
      (isClosed_Icc.sdiff hU_open).mem_of_tendsto htend (eventually_atTop.mpr ⟨N₀, hK_mem⟩)
    have h1lt := hf.one_lt_abs_deriv_iterate_of_not_postcritical hbdd (by omega : 1 ≤ 2 * s)
      (by simpa [h] using hL_fix)
      (fun k hk ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U
        (not_mem_U_iterate hU_bwd k hL_K.2) 1 (by simpa using hk))
      hd₀ (fun c hc m hm ↦ hKcrit_sep L hL_K c hc m hm)
    change 1 < |deriv h L| at h1lt
    have hdL_le : |deriv h L| ≤ 1 := by
      have hle_seq : ∀ m : ℕ, ∃ ξ_m : ℝ,
          dist ξ_m L ≤ dist (h^[m] z₁) L ∧ |deriv h ξ_m| ≤ 1 := by
        intro m
        rcases hmono_or_anti_h with hsm | hsa
        · have hsucc_le : h^[m + 1] z₁ ≤ L :=
            ge_of_tendsto htend (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hsm.monotone hk⟩)
          have hlt_m : h^[m] z₁ < L := lt_of_lt_of_le (hsm (Nat.lt_succ_self m)) hsucc_le
          obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope h hlt_m hcont_h.continuousOn
            (fun x _ ↦ (hdiff_h x).differentiableWithinAt)
          refine ⟨ξ, ?_, ?_⟩
          · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2),
              abs_of_neg (sub_neg.mpr hlt_m)]
            linarith [hξ.1]
          · have hnum : |h L - h (h^[m] z₁)| = L - h^[m + 1] z₁ := by
              rw [← Function.iterate_succ_apply' h m z₁, hL_fix,
                abs_of_nonneg (sub_nonneg.mpr hsucc_le)]
            rw [hξd, abs_div, hnum, abs_of_pos (sub_pos.mpr hlt_m), div_le_one (sub_pos.mpr hlt_m)]
            linarith [(hsm (Nat.lt_succ_self m)).le]
        · have hle_succ : L ≤ h^[m + 1] z₁ :=
            le_of_tendsto htend (eventually_atTop.mpr ⟨m + 1, fun k hk ↦ hsa.antitone hk⟩)
          have hlt_m : L < h^[m] z₁ := lt_of_le_of_lt hle_succ (hsa (Nat.lt_succ_self m))
          obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope h hlt_m hcont_h.continuousOn
            (fun x _ ↦ (hdiff_h x).differentiableWithinAt)
          refine ⟨ξ, ?_, ?_⟩
          · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1),
              abs_of_pos (sub_pos.mpr hlt_m)]
            linarith [hξ.2]
          · have hnum : |h (h^[m] z₁) - h L| = h^[m + 1] z₁ - L := by
              rw [← Function.iterate_succ_apply' h m z₁, hL_fix,
                abs_of_nonneg (sub_nonneg.mpr hle_succ)]
            rw [hξd, abs_div, hnum, abs_of_pos (sub_pos.mpr hlt_m), div_le_one (sub_pos.mpr hlt_m)]
            linarith [(hsa (Nat.lt_succ_self m)).le]
      choose ξ hξ_dist hξ_le using hle_seq
      have htend_ξ : Tendsto ξ atTop (𝓝 L) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_iff_dist_tendsto_zero.mp htend) (fun _ ↦ dist_nonneg) hξ_dist
      exact le_of_tendsto ((continuous_abs.comp hcont_dh).continuousAt.tendsto.comp htend_ξ)
        (Eventually.of_forall hξ_le)
    linarith
  have hlen_tend : Tendsto (fun m : ℕ ↦ |f^[m] B - f^[m] A|) atTop (𝓝 0) := by
    let J_m : ℕ → Set ℝ := fun m ↦ f^[m] '' Set.Ioo A B
    have hJ_meas : ∀ m : ℕ, MeasurableSet (J_m m) := fun m ↦ by
      obtain ⟨u_m, v_m, _, heq, _⟩ := himg_open m
      dsimp [J_m]
      rw [heq]
      exact isOpen_Ioo.measurableSet
    have hJ_vol : ∀ m : ℕ, MeasureTheory.volume (J_m m) =
        ENNReal.ofReal |f^[m] B - f^[m] A| := fun m ↦ by
      obtain ⟨u_m, v_m, _, heq, hlen⟩ := himg_open m
      dsimp [J_m]
      rw [heq, Real.volume_Ioo, hlen]
    have hJ_sub : (⋃ m : ℕ, J_m m) ⊆ Set.Icc (min a A) (max b B) := by
      rintro y hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨m, x, hx, rfl⟩ := hy
      obtain ⟨h1, h2⟩ := iterate_mem_Icc_min_max hmaps hleft hright x m
      exact ⟨(min_le_min_left a hx.1.le).trans h1, h2.trans (max_le_max_left b hx.2.le)⟩
    have htsum_lt : ∑' m : ℕ, MeasureTheory.volume (J_m m) < ⊤ := by
      rw [← MeasureTheory.measure_iUnion hdisj_iter hJ_meas]
      exact (MeasureTheory.measure_mono hJ_sub).trans_lt isCompact_Icc.measure_lt_top
    have htsum_ne : ∑' m : ℕ, ENNReal.ofReal |f^[m] B - f^[m] A| ≠ ⊤ := by
      simp_rw [← hJ_vol]
      exact htsum_lt.ne
    have htend_enn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal |f^[m] B - f^[m] A|) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum_ne
    have htend_real : Tendsto (fun m : ℕ ↦ (ENNReal.ofReal |f^[m] B - f^[m] A|).toReal)
        atTop (𝓝 (0 : ENNReal).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using htend_real
  have hAB_not_U : ∀ y ∈ Set.Icc A B, y ∉ U := by
    intro y hy hyU
    obtain ⟨N_y, hN_y⟩ := hU_enter y hyU
    obtain ⟨K_xm, hK_xm⟩ := orbit_enters_Icc hcont_f hmaps hleft hright xm
    have hxm_not_U : xm ∉ U := hIcc_not_U xm ⟨ha₁xm.le, hxmb₁.le⟩
    obtain ⟨m, hm_ge, hm_lt⟩ := ((eventually_ge_atTop (max N_y K_xm)).and
      (hlen_tend (Iio_mem_nhds hd₀))).exists
    have hym_V : f^[m] y ∈ V := hN_y m ((le_max_left N_y K_xm).trans hm_ge)
    have hxmm_K : f^[m] xm ∈ Set.Icc a b \ U :=
      ⟨hK_xm m ((le_max_right N_y K_xm).trans hm_ge), not_mem_U_iterate hU_bwd m hxm_not_U⟩
    have hd_sep : d₀ ≤ |f^[m] y - f^[m] xm| := hKV_sep (f^[m] xm) hxmm_K (f^[m] y) hym_V
    have hxm_AB : xm ∈ Set.Icc A B := ⟨(hA_le.trans_lt ha₁xm).le, (hxmb₁.trans_le hB_ge).le⟩
    have hA_AB : A ∈ Set.Icc A B := Set.left_mem_Icc.mpr hAB.le
    have hB_AB : B ∈ Set.Icc A B := Set.right_mem_Icc.mpr hAB.le
    have hd_le : |f^[m] y - f^[m] xm| ≤ |f^[m] B - f^[m] A| := by
      rcases hmono_AB m with hsm | hsa
      · have hy_lo : f^[m] A ≤ f^[m] y := hsm.monotoneOn hA_AB hy hy.1
        have hy_hi : f^[m] y ≤ f^[m] B := hsm.monotoneOn hy hB_AB hy.2
        have hx_lo : f^[m] A ≤ f^[m] xm := hsm.monotoneOn hA_AB hxm_AB hxm_AB.1
        have hx_hi : f^[m] xm ≤ f^[m] B := hsm.monotoneOn hxm_AB hB_AB hxm_AB.2
        rw [abs_of_pos (sub_pos.mpr (hsm hA_AB hB_AB hAB)), abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      · have hy_lo : f^[m] B ≤ f^[m] y := hsa.antitoneOn hy hB_AB hy.2
        have hy_hi : f^[m] y ≤ f^[m] A := hsa.antitoneOn hA_AB hy hy.1
        have hx_lo : f^[m] B ≤ f^[m] xm := hsa.antitoneOn hxm_AB hB_AB hxm_AB.2
        have hx_hi : f^[m] xm ≤ f^[m] A := hsa.antitoneOn hA_AB hxm_AB hxm_AB.1
        rw [abs_of_neg (sub_neg.mpr (hsa hA_AB hB_AB hAB)), neg_sub, abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
    change |f^[m] B - f^[m] A| < d₀ at hm_lt
    linarith
  let y_mid : ℝ := (A + B) / 2
  have hAy : A < y_mid := by dsimp [y_mid]; linarith
  have hyB : y_mid < B := by dsimp [y_mid]; linarith
  have hA_not_U : A ∉ U := hAB_not_U A (Set.left_mem_Icc.mpr hAB.le)
  have hy_not_U : y_mid ∉ U := hAB_not_U y_mid ⟨hAy.le, hyB.le⟩
  have hB_not_U : B ∉ U := hAB_not_U B (Set.right_mem_Icc.mpr hAB.le)
  obtain ⟨w_L₀, hw_L₀_lt, m_L, hm_L_crit⟩ := hSL_ne
  obtain ⟨w_R₀, hw_R₀_gt, m_R, hm_R_crit⟩ := hSR_ne
  have hm_L_pos : 1 ≤ m_L := by
    by_contra! hm0
    have heq0 : m_L = 0 := by omega
    subst heq0
    simp at hm_L_crit
  have hm_R_pos : 1 ≤ m_R := by
    by_contra! hm0
    have heq0 : m_R = 0 := by omega
    subst heq0
    simp at hm_R_crit
  have hw_L₀_A : w_L₀ < A := lt_of_le_of_ne (le_csSup hSL_bdd ⟨hw_L₀_lt, m_L, hm_L_crit⟩)
    (fun heq ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hA_not_U m_L (heq ▸ hm_L_crit))
  have hB_w_R₀ : B < w_R₀ := lt_of_le_of_ne (csInf_le hSR_bdd ⟨hw_R₀_gt, m_R, hm_R_crit⟩)
    (fun heq ↦ crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hB_not_U m_R (heq.symm ▸ hm_R_crit))
  let D : ℝ := max (A - w_L₀) (w_R₀ - B)
  have hD_pos : 0 < D := (sub_pos.mpr hw_L₀_A).trans_le (le_max_left _ _)
  obtain ⟨K_mid, hK_mid⟩ := orbit_enters_Icc hcont_f hmaps hleft hright y_mid
  let thresh : ℝ := min (d₀ / 2) (d₀ * (B - A) / (4 * D))
  have hthresh_pos : 0 < thresh :=
    lt_min (half_pos hd₀) (div_pos (mul_pos hd₀ (sub_pos.mpr hAB)) (by positivity))
  obtain ⟨M, hM_ge, hM_lt⟩ := ((eventually_ge_atTop (max m_L (max m_R K_mid))).and
    (hlen_tend (Iio_mem_nhds hthresh_pos))).exists
  change |f^[M] B - f^[M] A| < thresh at hM_lt
  have hm_L_M : m_L ≤ M := (le_max_left _ _).trans hM_ge
  have hm_R_M : m_R ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_ge
  have hK_M : K_mid ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM_ge
  have hym_K : f^[M] y_mid ∈ Set.Icc a b \ U :=
    ⟨hK_mid M hK_M, not_mem_U_iterate hU_bwd M hy_not_U⟩
  let C_L : Set ℝ := {x : ℝ | w_L₀ ≤ x ∧ x ≤ A ∧ deriv (f^[M]) x = 0}
  let C_R : Set ℝ := {x : ℝ | B ≤ x ∧ x ≤ w_R₀ ∧ deriv (f^[M]) x = 0}
  have hCL_closed : IsClosed C_L :=
    isClosed_Ici.inter (isClosed_Iic.inter (isClosed_singleton.preimage (hcont_diter M)))
  have hCR_closed : IsClosed C_R :=
    isClosed_Ici.inter (isClosed_Iic.inter (isClosed_singleton.preimage (hcont_diter M)))
  have hwL_CL : w_L₀ ∈ C_L := ⟨le_rfl, hw_L₀_A.le, by
    rw [show M = (M - m_L) + m_L by omega, Function.iterate_add,
      deriv_comp w_L₀ (hdiff_iter (M - m_L) (f^[m_L] w_L₀)) (hdiff_iter m_L w_L₀),
      hm_L_crit, mul_zero]⟩
  have hwR_CR : w_R₀ ∈ C_R := ⟨hB_w_R₀.le, le_rfl, by
    rw [show M = (M - m_R) + m_R by omega, Function.iterate_add,
      deriv_comp w_R₀ (hdiff_iter (M - m_R) (f^[m_R] w_R₀)) (hdiff_iter m_R w_R₀),
      hm_R_crit, mul_zero]⟩
  let L_M : ℝ := sSup C_L
  let R_M : ℝ := sInf C_R
  have hLM_mem : L_M ∈ C_L := hCL_closed.csSup_mem ⟨w_L₀, hwL_CL⟩ ⟨A, fun _ hx ↦ hx.2.1⟩
  have hRM_mem : R_M ∈ C_R := hCR_closed.csInf_mem ⟨w_R₀, hwR_CR⟩ ⟨B, fun _ hx ↦ hx.1⟩
  have hLM_A : L_M < A := lt_of_le_of_ne hLM_mem.2.1 (fun heq ↦
    crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hA_not_U M (heq ▸ hLM_mem.2.2))
  have hB_RM : B < R_M := lt_of_le_of_ne hRM_mem.1 (fun heq ↦
    crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hB_not_U M (heq.symm ▸ hRM_mem.2.2))
  have hnc_LR : ∀ x ∈ Set.Ioo L_M R_M, deriv (f^[M]) x ≠ 0 := by
    intro x hx hcd
    rcases lt_trichotomy x A with hxA | rfl | hAx
    · have hle : x ≤ L_M := le_csSup ⟨A, fun _ h ↦ h.2.1⟩ ⟨hLM_mem.1.trans hx.1.le, hxA.le, hcd⟩
      linarith [hx.1]
    · exact crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hA_not_U M hcd
    · rcases le_or_gt x B with hxB | hBx
      · exact crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U
          (hAB_not_U x ⟨hAx.le, hxB⟩) M hcd
      · have hle : R_M ≤ x :=
          csInf_le ⟨B, fun _ h ↦ h.1⟩ ⟨hBx.le, hx.2.le.trans hRM_mem.2.1, hcd⟩
        linarith [hx.2]
  have hd_LM : d₀ ≤ |f^[M] L_M - f^[M] y_mid| := by
    obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f M L_M hLM_mem.2.2
    have h1 := hKcrit_sep (f^[M] y_mid) hym_K (f^[j] L_M) hfc (M - j) (by omega)
    rwa [← Function.iterate_add_apply, show (M - j) + j = M by omega] at h1
  have hd_RM : d₀ ≤ |f^[M] R_M - f^[M] y_mid| := by
    obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f M R_M hRM_mem.2.2
    have h1 := hKcrit_sep (f^[M] y_mid) hym_K (f^[j] R_M) hfc (M - j) (by omega)
    rwa [← Function.iterate_add_apply, show (M - j) + j = M by omega] at h1
  obtain ⟨δ_L, hδ_L, hball_L⟩ := Metric.continuousAt_iff.mp
    ((hcont_iter M).continuousAt (x := L_M)) (d₀ / 2) (half_pos hd₀)
  obtain ⟨δ_R, hδ_R, hball_R⟩ := Metric.continuousAt_iff.mp
    ((hcont_iter M).continuousAt (x := R_M)) (d₀ / 2) (half_pos hd₀)
  let L'_M : ℝ := L_M + min (δ_L / 2) ((A - L_M) / 2)
  let R'_M : ℝ := R_M - min (δ_R / 2) ((R_M - B) / 2)
  have hLL' : L_M < L'_M := by
    dsimp [L'_M]; linarith [lt_min (half_pos hδ_L) (half_pos (sub_pos.mpr hLM_A))]
  have hL'A : L'_M < A := by
    dsimp [L'_M]; linarith [min_le_right (δ_L / 2) ((A - L_M) / 2)]
  have hBR' : B < R'_M := by
    dsimp [R'_M]; linarith [min_le_right (δ_R / 2) ((R_M - B) / 2)]
  have hR'R : R'_M < R_M := by
    dsimp [R'_M]; linarith [lt_min (half_pos hδ_R) (half_pos (sub_pos.mpr hB_RM))]
  have hnc_L'R' : ∀ x ∈ Set.Icc L'_M R'_M, deriv (f^[M]) x ≠ 0 :=
    fun x hx ↦ hnc_LR x ⟨hLL'.trans_le hx.1, hx.2.trans_lt hR'R⟩
  have hS_M : HasNonposSchwarzianOn (f^[M]) (Set.Icc L'_M R'_M) :=
    (hf.iterate (Set.mapsTo_univ _ _) (by omega : 1 ≤ M)).hasNonposSchwarzianOn.mono
      (Set.subset_univ _)
  have hmono_L'R' : StrictMonoOn (f^[M]) (Set.Icc L'_M R'_M) ∨
      StrictAntiOn (f^[M]) (Set.Icc L'_M R'_M) :=
    strictMono_or_anti_on_of_deriv_ne_zero (hL'A.trans (hAB.trans hBR'))
      (hcont_iter M) (hcont_diter M) hnc_L'R'
  have hd_L'M : d₀ / 2 ≤ |f^[M] L'_M - f^[M] y_mid| := by
    have hdist : dist L'_M L_M < δ_L := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hLL')]
      dsimp [L'_M]; linarith [min_le_left (δ_L / 2) ((A - L_M) / 2)]
    have h1 := hball_L hdist
    rw [Real.dist_eq] at h1
    have htri := abs_sub_le (f^[M] L_M) (f^[M] L'_M) (f^[M] y_mid)
    rw [abs_sub_comm (f^[M] L_M) (f^[M] L'_M)] at htri
    linarith
  have hd_R'M : d₀ / 2 ≤ |f^[M] R'_M - f^[M] y_mid| := by
    have hdist : dist R'_M R_M < δ_R := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hR'R)]
      dsimp [R'_M]; linarith [min_le_left (δ_R / 2) ((R_M - B) / 2)]
    have h1 := hball_R hdist
    rw [Real.dist_eq] at h1
    have htri := abs_sub_le (f^[M] R_M) (f^[M] R'_M) (f^[M] y_mid)
    rw [abs_sub_comm (f^[M] R_M) (f^[M] R'_M)] at htri
    linarith
  have hAL'_le : A - L'_M ≤ D := calc
    A - L'_M ≤ A - L_M := by linarith
    _ ≤ A - w_L₀ := by linarith [hLM_mem.1]
    _ ≤ D := le_max_left _ _
  have hR'B_le : R'_M - B ≤ D := calc
    R'_M - B ≤ R_M - B := by linarith
    _ ≤ w_R₀ - B := by linarith [hRM_mem.2.1]
    _ ≤ D := le_max_right _ _
  have hL'_mem : L'_M ∈ Set.Icc L'_M R'_M :=
    Set.left_mem_Icc.mpr (hL'A.trans (hAB.trans hBR')).le
  have hA_mem : A ∈ Set.Icc L'_M R'_M := ⟨hL'A.le, (hAB.trans hBR').le⟩
  have hy_mem : y_mid ∈ Set.Icc L'_M R'_M := ⟨(hL'A.trans hAy).le, (hyB.trans hBR').le⟩
  have hB_mem : B ∈ Set.Icc L'_M R'_M := ⟨(hL'A.trans hAB).le, hBR'.le⟩
  have hR'_mem : R'_M ∈ Set.Icc L'_M R'_M :=
    Set.right_mem_Icc.mpr (hL'A.trans (hAB.trans hBR')).le
  have hI_pos : 0 < |f^[M] B - f^[M] A| := by
    rcases hmono_L'R' with hsm | hsa
    · exact abs_pos.mpr (sub_pos.mpr (hsm hA_mem hB_mem hAB)).ne'
    · exact abs_pos.mpr (sub_neg.mpr (hsa hA_mem hB_mem hAB)).ne
  have hI_lt1 : |f^[M] B - f^[M] A| < d₀ / 2 := hM_lt.trans_le (min_le_left _ _)
  have hI_lt2 : |f^[M] B - f^[M] A| < d₀ * (B - A) / (4 * D) :=
    hM_lt.trans_le (min_le_right _ _)
  have hcr_strict : 2 + 4 * |f^[M] B - f^[M] A| / d₀ < 2 + (B - A) / D := by
    have hdiv : 4 * |f^[M] B - f^[M] A| / d₀ < (B - A) / D := by
      rw [div_lt_div_iff₀ hd₀ hD_pos]
      have h1 : |f^[M] B - f^[M] A| * (4 * D) < d₀ * (B - A) :=
        (lt_div_iff₀ (by positivity : 0 < 4 * D)).mp hI_lt2
      linarith
    linarith
  rcases le_total |f^[M] y_mid - f^[M] A| |f^[M] B - f^[M] y_mid| with hmid_le | hmid_le
  · have hcr := crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn hL'A hAy hyB
      (hS_M.mono (Set.Icc_subset_Icc le_rfl hBR'.le))
      (fun x hx ↦ hnc_L'R' x ⟨hx.1, hx.2.trans hBR'.le⟩)
    have hcr_lhs : 2 + (B - A) / D ≤ crossRatio L'_M A y_mid B := by
      have heq : crossRatio L'_M A y_mid B = 2 + (B - A) / (A - L'_M) := by
        have h1 : A - L'_M ≠ 0 := (sub_pos.mpr hL'A).ne'
        have h2 : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
        have hy1 : y_mid - L'_M = (A + B - 2 * L'_M) / 2 := by dsimp [y_mid]; ring
        have hy2 : B - y_mid = (B - A) / 2 := by dsimp [y_mid]; ring
        rw [crossRatio_def, hy1, hy2]
        field_simp [h1, h2]
        ring
      rw [heq]
      linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hAB.le) (sub_pos.mpr hL'A) hAL'_le]
    have hcr_rhs : absCrossRatio (f^[M] L'_M) (f^[M] A) (f^[M] y_mid) (f^[M] B) ≤
        2 + 4 * |f^[M] B - f^[M] A| / d₀ :=
      absCrossRatio_blowup_bound hd₀
        (abs_sub_add_of_between hmono_L'R' hL'_mem hA_mem hy_mem hL'A hAy)
        (abs_sub_add_of_between hmono_L'R' hA_mem hy_mem hB_mem hAy hyB)
        hmid_le (by rw [abs_sub_comm]; exact hd_L'M) hI_pos hI_lt1
    linarith
  · have hcr := crossRatio_le_absCrossRatio_of_hasNonposSchwarzianOn hAy hyB hBR'
      (hS_M.mono (Set.Icc_subset_Icc hL'A.le le_rfl))
      (fun x hx ↦ hnc_L'R' x ⟨hL'A.le.trans hx.1, hx.2⟩)
    have hcr_lhs : 2 + (B - A) / D ≤ crossRatio A y_mid B R'_M := by
      have heq : crossRatio A y_mid B R'_M = 2 + (B - A) / (R'_M - B) := by
        have h1 : R'_M - B ≠ 0 := (sub_pos.mpr hBR').ne'
        have h2 : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
        have hy1 : y_mid - A = (B - A) / 2 := by dsimp [y_mid]; ring
        have hy2 : R'_M - y_mid = (2 * R'_M - A - B) / 2 := by dsimp [y_mid]; ring
        rw [crossRatio_def, hy1, hy2]
        field_simp [h1, h2]
        ring
      rw [heq]
      linarith [div_le_div_of_nonneg_left (sub_nonneg.mpr hAB.le) (sub_pos.mpr hBR') hR'B_le]
    have habs_rev : absCrossRatio (f^[M] A) (f^[M] y_mid) (f^[M] B) (f^[M] R'_M) =
        absCrossRatio (f^[M] R'_M) (f^[M] B) (f^[M] y_mid) (f^[M] A) := by
      rw [absCrossRatio_def, absCrossRatio_def, abs_sub_comm (f^[M] A),
        abs_sub_comm (f^[M] y_mid) (f^[M] R'_M), abs_sub_comm (f^[M] A) (f^[M] y_mid),
        abs_sub_comm (f^[M] B) (f^[M] R'_M)]
      ring
    have hsum1 : |f^[M] y_mid - f^[M] R'_M| =
        |f^[M] B - f^[M] R'_M| + |f^[M] y_mid - f^[M] B| := by
      rw [abs_sub_comm (f^[M] y_mid) (f^[M] R'_M), abs_sub_comm (f^[M] B) (f^[M] R'_M),
        abs_sub_comm (f^[M] y_mid) (f^[M] B), add_comm]
      exact abs_sub_add_of_between hmono_L'R' hy_mem hB_mem hR'_mem hyB hBR'
    have hsum2 : |f^[M] A - f^[M] B| = |f^[M] y_mid - f^[M] B| + |f^[M] A - f^[M] y_mid| := by
      rw [abs_sub_comm (f^[M] A) (f^[M] B), abs_sub_comm (f^[M] y_mid) (f^[M] B),
        abs_sub_comm (f^[M] A) (f^[M] y_mid), add_comm]
      exact abs_sub_add_of_between hmono_L'R' hA_mem hy_mem hB_mem hAy hyB
    have hcr_rhs : absCrossRatio (f^[M] A) (f^[M] y_mid) (f^[M] B) (f^[M] R'_M) ≤
        2 + 4 * |f^[M] B - f^[M] A| / d₀ := by
      rw [habs_rev, abs_sub_comm (f^[M] B) (f^[M] A)]
      exact absCrossRatio_blowup_bound hd₀ hsum1 hsum2
        (by rw [abs_sub_comm (f^[M] y_mid) (f^[M] B), abs_sub_comm (f^[M] A) (f^[M] y_mid)]
            exact hmid_le)
        (by rw [abs_sub_comm (f^[M] y_mid) (f^[M] R'_M)]; exact hd_R'M)
        (by rw [abs_sub_comm (f^[M] A) (f^[M] B)]; exact hI_pos)
        (by rw [abs_sub_comm (f^[M] A) (f^[M] B)]; exact hI_lt1)
    linarith

end BasinDensity

end Dynamics
