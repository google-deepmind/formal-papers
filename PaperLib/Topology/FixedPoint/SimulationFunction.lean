module

public import PaperLib.Topology.FixedPoint.CClassFunction
public import PaperLib.Topology.FixedPoint.WeakContraction
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Coincidence Points, Non-Cauchy Subsequences, and Simulation Functions

This module develops general coincidence points, points of coincidence, and weak compatibility for
pairs of mappings (`Function.IsCoincidencePt`, `Function.IsPointOfCoincidence`, and
`Function.AreWeaklyCompatible`, factored onto `Function.WeaklyCompatible` from
`PaperLib.Topology.FixedPoint.WeakContraction`) together with the Abbas–Jungck common fixed-point
reduction, Radenović–Chandok's five-limit subsequence extraction lemma for non-Cauchy sequences with
vanishing consecutive displacements (`exists_subseq_five_dist_tendsto_of_not_cauchySeq`),
property $C_G$ (`HasCGProperty`), simulation functions (`IsSimulationFunction`), and
$C_G$-simulation functions (`IsCGSimulationFunction`), together with canonical subtractive, linear,
and rational witnesses and separation examples.

## Main declarations

- `Function.IsCoincidencePt`, `Function.IsPointOfCoincidence`, `Function.AreWeaklyCompatible`,
  `Function.AreWeaklyCompatible.isFixedPt_of_unique_isPointOfCoincidence`,
  `Function.AreWeaklyCompatible.existsUnique_common_fixedPt`: coincidence points, weak
  compatibility, and the Abbas–Jungck common fixed-point theorem.
- `exists_subseq_five_dist_tendsto_of_not_cauchySeq`: strictly monotone subsequence extraction
  yielding all five limit distances equal to $\varepsilon > 0$ for non-Cauchy sequences with
  $d(x_n, x_{n+1}) \to 0$.
- `HasCGProperty`, `hasCGProperty_sub`, `hasCGProperty_div_one_add_one`,
  `not_hasCGProperty_div_one_add_zero`: Radenović–Chandok property $C_G$ with parameter
  $c_G \ge 0$.
- `ereal_limsup_lt_iff_exists_lt_eventually_le`, `IsSimulationFunction`,
  `IsCGSimulationFunction`, `isCGSimulationFunction_sub_zero_iff`,
  `isSimulationFunction_mul_sub`, `isSimulationFunction_div_one_add_sub`,
  `isCGSimulationFunction_div_one_add_sub_one`: non-totalized extended-real `limsup` bridge,
  simulation functions, $C_G$-simulation functions, and separating families.

## References

* D. K. Patel, P. R. Patle, L. Budhia, D. Gopal, *Coincidence point results involving a
  generalized class of simulation functions*, arXiv:1708.05693 (2017) (source licensed under CC
  BY 4.0).
-/

public section

namespace Function

section CoincidencePoints

variable {α β : Type*}

/-- A point $x \in \alpha$ is a *coincidence point* of two maps $f, g : \alpha \to \beta$ if
$f(x) = g(x)$. -/
@[expose]
def IsCoincidencePt (f g : α → β) (x : α) : Prop :=
  f x = g x

/-- Explicit unfolding identity for `Function.IsCoincidencePt`. -/
lemma isCoincidencePt_def (f g : α → β) (x : α) :
    IsCoincidencePt f g x = (f x = g x) :=
  rfl

/-- Unfolding characterization of `Function.IsCoincidencePt`. -/
@[simp, grind =]
lemma isCoincidencePt_iff {f g : α → β} {x : α} : IsCoincidencePt f g x ↔ f x = g x :=
  Iff.rfl

/-- Unpack equality from `IsCoincidencePt`. -/
lemma IsCoincidencePt.eq {f g : α → β} {x : α} (hx : IsCoincidencePt f g x) : f x = g x :=
  hx

/-- Symmetry of coincidence points in the pair of maps. -/
lemma IsCoincidencePt.symm {f g : α → β} {x : α} (hx : IsCoincidencePt f g x) :
    IsCoincidencePt g f x :=
  Eq.symm hx

/-- Coincidence with `id` on the right reduces to `IsFixedPt`. -/
lemma isCoincidencePt_id_right_iff {f : α → α} {x : α} :
    IsCoincidencePt f id x ↔ IsFixedPt f x :=
  Iff.rfl

/-- Coincidence with `id` on the left reduces to `IsFixedPt`. -/
lemma isCoincidencePt_id_left_iff {f : α → α} {x : α} :
    IsCoincidencePt id f x ↔ IsFixedPt f x :=
  eq_comm

/-- A point $u \in \beta$ is a *point of coincidence* of two maps $f, g : \alpha \to \beta$ if
there exists $x \in \alpha$ with $f(x) = u$ and $g(x) = u$. -/
@[expose]
def IsPointOfCoincidence (f g : α → β) (u : β) : Prop :=
  ∃ x : α, f x = u ∧ g x = u

/-- Explicit unfolding identity for `Function.IsPointOfCoincidence`. -/
lemma isPointOfCoincidence_def (f g : α → β) (u : β) :
    IsPointOfCoincidence f g u = ∃ x : α, f x = u ∧ g x = u :=
  rfl

/-- Unfolding characterization of `Function.IsPointOfCoincidence`. -/
@[simp, grind =]
lemma isPointOfCoincidence_iff {f g : α → β} {u : β} :
    IsPointOfCoincidence f g u ↔ ∃ x : α, f x = u ∧ g x = u :=
  Iff.rfl

/-- If $x$ is a coincidence point of $f$ and $g$, then $f(x)$ is a point of coincidence. -/
lemma IsCoincidencePt.isPointOfCoincidence_left {f g : α → β} {x : α}
    (hx : IsCoincidencePt f g x) : IsPointOfCoincidence f g (f x) :=
  ⟨x, rfl, hx.symm⟩

/-- If $x$ is a coincidence point of $f$ and $g$, then $g(x)$ is a point of coincidence. -/
lemma IsCoincidencePt.isPointOfCoincidence_right {f g : α → β} {x : α}
    (hx : IsCoincidencePt f g x) : IsPointOfCoincidence f g (g x) :=
  ⟨x, hx, rfl⟩

/-- Symmetry of points of coincidence in the pair of maps. -/
lemma isPointOfCoincidence_comm {f g : α → β} {u : β} :
    IsPointOfCoincidence f g u ↔ IsPointOfCoincidence g f u :=
  ⟨fun ⟨x, hfx, hgx⟩ ↦ ⟨x, hgx, hfx⟩, fun ⟨x, hgx, hfx⟩ ↦ ⟨x, hfx, hgx⟩⟩

/-- Points of coincidence with `id` on the right coincide with fixed points. -/
lemma isPointOfCoincidence_id_right_iff {f : α → α} {u : α} :
    IsPointOfCoincidence f id u ↔ IsFixedPt f u :=
  ⟨fun ⟨_, hfx, hx⟩ ↦ hx ▸ hfx, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Points of coincidence with `id` on the left coincide with fixed points. -/
lemma isPointOfCoincidence_id_left_iff {f : α → α} {u : α} :
    IsPointOfCoincidence id f u ↔ IsFixedPt f u := by
  rw [isPointOfCoincidence_comm, isPointOfCoincidence_id_right_iff]

/-- Two self-mappings $f, g : \alpha \to \alpha$ are *weakly compatible* if they commute at every
coincidence point: $f(x) = g(x) \implies f(g(x)) = g(f(x))$. Factored onto the canonical
`Function.WeaklyCompatible`. -/
@[expose]
def AreWeaklyCompatible (f g : α → α) : Prop :=
  WeaklyCompatible f g

/-- Explicit unfolding identity for `Function.AreWeaklyCompatible`. -/
lemma areWeaklyCompatible_def (f g : α → α) :
    AreWeaklyCompatible f g = ∀ x : α, IsCoincidencePt f g x → f (g x) = g (f x) :=
  rfl

/-- Unfolding characterization of `Function.AreWeaklyCompatible`. -/
@[grind =]
lemma areWeaklyCompatible_iff {f g : α → α} :
    AreWeaklyCompatible f g ↔ ∀ x : α, f x = g x → f (g x) = g (f x) :=
  Iff.rfl

/-- Commuting self-mappings are weakly compatible. -/
lemma Commute.areWeaklyCompatible {f g : α → α} (hcomm : _root_.Function.Commute f g) :
    AreWeaklyCompatible f g :=
  hcomm.weaklyCompatible

/-- Weak compatibility is symmetric in the two self-mappings. -/
lemma AreWeaklyCompatible.symm {f g : α → α} (h : AreWeaklyCompatible f g) :
    AreWeaklyCompatible g f :=
  WeaklyCompatible.symm h

/-- Every self-mapping is weakly compatible with `id` on the right. -/
@[simp]
lemma areWeaklyCompatible_id_right (f : α → α) : AreWeaklyCompatible f id :=
  weaklyCompatible_id_right f

/-- Every self-mapping is weakly compatible with `id` on the left. -/
@[simp]
lemma areWeaklyCompatible_id_left (f : α → α) : AreWeaklyCompatible id f :=
  weaklyCompatible_id_left f

/-- If $f$ and $g$ are weakly compatible and $x$ is a coincidence point, then $f(x)$ is also a
coincidence point of $f$ and $g$. -/
theorem AreWeaklyCompatible.isCoincidencePt_apply {f g : α → α}
    (hw : AreWeaklyCompatible f g) {x : α} (hx : IsCoincidencePt f g x) :
    IsCoincidencePt f g (f x) := by
  have hcomm : f (g x) = g (f x) := WeaklyCompatible.commute_of_eq hw hx
  rw [isCoincidencePt_iff, ← hcomm, hx.eq]

/-- **Abbas–Jungck Proposition** (explicit point form): if $f$ and $g$ are weakly compatible
self-mappings of $\alpha$ having a unique point of coincidence $u$, then $u$ is a common fixed
point of $f$ and $g$, and is the unique common fixed point of $f$ and $g$. -/
theorem AreWeaklyCompatible.isFixedPt_of_unique_isPointOfCoincidence {f g : α → α}
    (hw : AreWeaklyCompatible f g) {u : α} (hu : IsPointOfCoincidence f g u)
    (huniq : ∀ w : α, IsPointOfCoincidence f g w → w = u) :
    (IsFixedPt f u ∧ IsFixedPt g u) ∧ ∀ w : α, IsFixedPt f w ∧ IsFixedPt g w → w = u := by
  obtain ⟨x, hfx, hgx⟩ := hu
  have hcoinc : IsCoincidencePt f g x := hfx.trans hgx.symm
  have hfu : f u = g u := by
    have hcomm : f (g x) = g (f x) := WeaklyCompatible.commute_of_eq hw hcoinc
    rwa [hgx, hfx] at hcomm
  have hfp_f : f u = u := huniq (f u) ⟨u, rfl, hfu.symm⟩
  have hfp_g : g u = u := hfu.symm.trans hfp_f
  refine ⟨⟨hfp_f, hfp_g⟩, fun w ⟨hwf, hwg⟩ ↦ huniq w ⟨w, hwf, hwg⟩⟩

/-- **Abbas–Jungck Proposition** (existence-and-uniqueness form): if $f$ and $g$ are weakly
compatible self-mappings with a unique point of coincidence, then $f$ and $g$ admit a unique
common fixed point. -/
theorem AreWeaklyCompatible.existsUnique_common_fixedPt {f g : α → α}
    (hw : AreWeaklyCompatible f g) (huniq : ∃! u : α, IsPointOfCoincidence f g u) :
    ∃! u : α, IsFixedPt f u ∧ IsFixedPt g u := by
  obtain ⟨u, hu, hle⟩ := huniq
  have h := hw.isFixedPt_of_unique_isPointOfCoincidence hu hle
  exact ⟨u, h.1, h.2⟩

end CoincidencePoints

end Function

section CoincidenceWitnesses

open Function

/-- A non-commuting, weakly compatible pair on $\mathbb{R}$:
$x \mapsto \text{if } x = 0 \text{ then } 0 \text{ else } -1$ and
$x \mapsto \text{if } x = 0 \text{ then } 0 \text{ else } x^2 + 1$ commute at their unique
coincidence point $0$ and therefore satisfy `Function.AreWeaklyCompatible`. -/
theorem areWeaklyCompatible_zero_piecewise :
    AreWeaklyCompatible (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else -1)
      (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else x ^ 2 + 1) := by
  intro x hx
  dsimp only at hx
  split_ifs at hx with h0
  · simp [h0]
  · nlinarith [sq_nonneg x]

/-- The pair of `areWeaklyCompatible_zero_piecewise` does not commute globally on $\mathbb{R}$. -/
theorem not_commute_zero_piecewise :
    ¬ Function.Commute (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else -1)
      (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else x ^ 2 + 1) := by
  intro hcomm
  have h1 := hcomm.eq (1 : ℝ)
  norm_num at h1

/-- Sharpness witness for the Abbas–Jungck proposition: the maps $f(x) = \text{if } x = 1 \text{
then } 0 \text{ else } 1$ and $g(x) = \text{if } x = 1 \text{ then } 0 \text{ else } 2$ on
$\mathbb{R}$ admit a unique point of coincidence $0$, fail weak compatibility at $x = 1$, and
possess no common fixed point. -/
theorem existsUnique_isPointOfCoincidence_zero_one_two :
    ∃! u : ℝ, IsPointOfCoincidence (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 1)
      (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 2) u := by
  refine ⟨0, ⟨1, by simp, by simp⟩, fun u ⟨x, hfx, hgx⟩ ↦ ?_⟩
  by_cases hx : x = 1
  · simp [hx] at hfx
    exact hfx.symm
  · simp [hx] at hfx hgx
    linarith

/-- The maps of `existsUnique_isPointOfCoincidence_zero_one_two` are not weakly compatible. -/
theorem not_areWeaklyCompatible_zero_one_two :
    ¬ AreWeaklyCompatible (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 1)
      (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 2) := by
  intro hw
  have h1 := hw 1 (by simp)
  norm_num at h1

/-- Without weak compatibility, a unique point of coincidence need not yield a common fixed point.
-/
theorem not_exists_common_fixedPt_zero_one_two :
    ¬ ∃ u : ℝ, IsFixedPt (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 1) u ∧
      IsFixedPt (fun x : ℝ ↦ if x = 1 then (0 : ℝ) else 2) u := by
  rintro ⟨u, hu1, hu2⟩
  by_cases h : u = 1
  · simp [IsFixedPt, h] at hu1
  · simp [IsFixedPt, h] at hu1 hu2
    linarith

end CoincidenceWitnesses

section NonCauchySubsequence

open Filter
open scoped Topology

private lemma tendsto_dist_shift_of_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {p p' q q' : ℕ → ℕ} {ε : ℝ}
    (hpq : Tendsto (fun k ↦ dist (x (p k)) (x (q k))) atTop (𝓝 ε))
    (hp : Tendsto (fun k ↦ dist (x (p' k)) (x (p k))) atTop (𝓝 0))
    (hq : Tendsto (fun k ↦ dist (x (q' k)) (x (q k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (x (p' k)) (x (q' k))) atTop (𝓝 ε) := by
  have hlow : Tendsto (fun k ↦ dist (x (p k)) (x (q k)) - dist (x (p' k)) (x (p k)) -
      dist (x (q' k)) (x (q k))) atTop (𝓝 ε) := by
    simpa using (hpq.sub hp).sub hq
  have hup : Tendsto (fun k ↦ dist (x (p k)) (x (q k)) + dist (x (p' k)) (x (p k)) +
      dist (x (q' k)) (x (q k))) atTop (𝓝 ε) := by
    simpa using (hpq.add hp).add hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
  · have h1 := dist_triangle (x (p k)) (x (p' k)) (x (q' k))
    have h2 := dist_triangle (x (p k)) (x (q' k)) (x (q k))
    rw [dist_comm (x (p k)) (x (p' k))] at h1
    linarith
  · have h1 := dist_triangle (x (p' k)) (x (p k)) (x (q' k))
    have h2 := dist_triangle (x (p k)) (x (q k)) (x (q' k))
    rw [dist_comm (x (q k)) (x (q' k))] at h2
    linarith

/-- **Radenović–Chandok Five-Limit Non-Cauchy Subsequence Lemma**: on a pseudometric space, if
$(x_n)_{n \ge 0}$ is not Cauchy while $d(x_n, x_{n+1}) \to 0$, then there exist $\varepsilon > 0$
and strictly increasing index sequences $m, n : \mathbb{N} \to \mathbb{N}$ satisfying
$k < m(k) < n(k)$ and $d(x_{m(k)}, x_{n(k)}) \ge \varepsilon$ for all $k \in \mathbb{N}$ such that
all five shifted distance sequences $d(x_{m(k)}, x_{n(k)})$, $d(x_{m(k)}, x_{n(k)+1})$,
$d(x_{m(k)-1}, x_{n(k)})$, $d(x_{m(k)-1}, x_{n(k)+1})$, and $d(x_{m(k)+1}, x_{n(k)+1})$ converge to
$\varepsilon$. -/
theorem exists_subseq_five_dist_tendsto_of_not_cauchySeq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, StrictMono m ∧ StrictMono n ∧
      (∀ k, k < m k ∧ m k < n k ∧ ε ≤ dist (x (m k)) (x (n k))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k - 1)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hstep_pair : ∀ K : ℕ, ∃ p : ℕ × ℕ, K < p.1 ∧ p.1 < p.2 ∧
      ε ≤ dist (x p.1) (x p.2) ∧ dist (x p.1) (x (p.2 - 1)) < ε := by
    intro K
    obtain ⟨a, ha, b, hb, hab⟩ := hbad (K + 1 + N₀)
    have hne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab
      linarith
    have hlo_lt_hi : min a b < max a b := min_lt_max.mpr hne
    have hdist_lh : ε ≤ dist (x (min a b)) (x (max a b)) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hab
      · simpa [min_eq_right hle, max_eq_left hle, dist_comm] using hab
    let P : ℕ → Prop := fun d ↦ ε ≤ dist (x (min a b)) (x (min a b + d + 1))
    have hex_d : ∃ d : ℕ, P d := ⟨max a b - min a b - 1, by
      have heq : min a b + (max a b - min a b - 1) + 1 = max a b := by omega
      dsimp only [P]
      rwa [heq]⟩
    let d := Nat.find hex_d
    have hd : ε ≤ dist (x (min a b)) (x (min a b + d + 1)) := Nat.find_spec hex_d
    have hd_pos : 0 < d := by
      by_contra hd0
      have h0 : d = 0 := by omega
      rw [h0, Nat.add_zero] at hd
      have hlo_ge : N₀ ≤ min a b := le_trans (by omega) (le_min ha hb)
      linarith [hstep_lt (min a b) hlo_ge]
    have hprev : dist (x (min a b)) (x (min a b + d)) < ε := by
      have hlt := Nat.find_min hex_d (by omega : d - 1 < d)
      have heq : min a b + (d - 1) + 1 = min a b + d := by omega
      dsimp only [P] at hlt
      rw [heq] at hlt
      exact not_le.mp hlt
    refine ⟨(min a b, min a b + d + 1), by omega, by omega, hd, by simpa using hprev⟩
  let seq : ℕ → ℕ × ℕ := Nat.rec (Classical.choose (hstep_pair 0))
    fun k pk ↦ Classical.choose (hstep_pair (max (k + 1) pk.2))
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  let n : ℕ → ℕ := fun k ↦ (seq k).2
  have hm0 : ∀ k, k < m k ∧ m k < n k ∧ ε ≤ dist (x (m k)) (x (n k)) ∧
      dist (x (m k)) (x (n k - 1)) < ε := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec (hstep_pair 0)
    | succ j =>
      have hspec := Classical.choose_spec (hstep_pair (max (j + 1) (seq j).2))
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  have hstep_seq : ∀ k, n k < m (k + 1) := fun k ↦ by
    have hspec := Classical.choose_spec (hstep_pair (max (k + 1) (seq k).2))
    exact lt_of_le_of_lt (le_max_right _ _) hspec.1
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (hm0 k).2.1 (hstep_seq k)
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (hstep_seq k) (hm0 (k + 1)).2.1
  have hm_top : Tendsto m atTop atTop := hm_mono.tendsto_atTop
  have hm_pred_top : Tendsto (fun k ↦ m k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by
      have hkm := (hm0 k).1
      omega⟩
  have hn_top : Tendsto n atTop atTop := hn_mono.tendsto_atTop
  have hn_pred_top : Tendsto (fun k ↦ n k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by
      have hkn := lt_trans (hm0 k).1 (hm0 k).2.1
      omega⟩
  have hm_succ : Tendsto (fun k ↦ dist (x (m k + 1)) (x (m k))) atTop (𝓝 0) :=
    ((hstep.comp hm_top).congr fun k ↦ by simp [dist_comm])
  have hm_pred : Tendsto (fun k ↦ dist (x (m k - 1)) (x (m k))) atTop (𝓝 0) := by
    refine (hstep.comp hm_pred_top).congr fun k ↦ ?_
    have hk_pos : 1 ≤ m k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le k) (hm0 k).1)
    dsimp only [Function.comp_apply]
    rw [Nat.sub_add_cancel hk_pos]
  have hn_succ : Tendsto (fun k ↦ dist (x (n k + 1)) (x (n k))) atTop (𝓝 0) :=
    ((hstep.comp hn_top).congr fun k ↦ by simp [dist_comm])
  have hmn : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (𝓝 ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (x (n k - 1)) (x (n k))) atTop (𝓝 ε) := by
      have hn_step : Tendsto (fun k ↦ dist (x (n k - 1)) (x (n k))) atTop (𝓝 0) := by
        refine (hstep.comp hn_pred_top).congr fun k ↦ ?_
        have hn_pos : 1 ≤ n k := Nat.succ_le_of_lt
          (lt_of_le_of_lt (Nat.zero_le k) (lt_trans (hm0 k).1 (hm0 k).2.1))
        dsimp only [Function.comp_apply]
        rw [Nat.sub_add_cancel hn_pos]
      simpa using (tendsto_const_nhds (x := ε)).add hn_step
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k ↦ (hm0 k).2.2.1) (fun k ↦ ?_)
    linarith [dist_triangle (x (m k)) (x (n k - 1)) (x (n k)), (hm0 k).2.2.2]
  have h0_m : Tendsto (fun k ↦ dist (x (m k)) (x (m k))) atTop (𝓝 0) := by simp
  have h0_n : Tendsto (fun k ↦ dist (x (n k)) (x (n k))) atTop (𝓝 0) := by simp
  refine ⟨ε, hε, m, n, hm_mono, hn_mono, fun k ↦ ⟨(hm0 k).1, (hm0 k).2.1, (hm0 k).2.2.1⟩,
    hmn,
    tendsto_dist_shift_of_tendsto_zero hmn h0_m hn_succ,
    tendsto_dist_shift_of_tendsto_zero hmn hm_pred h0_n,
    tendsto_dist_shift_of_tendsto_zero hmn hm_pred hn_succ,
    tendsto_dist_shift_of_tendsto_zero hmn hm_succ hn_succ⟩

end NonCauchySubsequence

section SimulationFunctions

open Filter
open scoped Topology

/-- Radenović–Chandok property $C_G$: a mapping $G : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
has property $C_G$ at threshold $c_G \ge 0$ if for all $s, t \ge 0$, $G(s, t) > c_G \implies s > t$,
and $G(t, t) \le c_G$ for all $t \ge 0$. -/
@[expose]
def HasCGProperty (G : ℝ → ℝ → ℝ) (cG : ℝ) : Prop :=
  0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ cG

/-- Explicit unfolding identity for `HasCGProperty`. -/
lemma hasCGProperty_def (G : ℝ → ℝ → ℝ) (cG : ℝ) :
    HasCGProperty G cG =
      (0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ cG) :=
  rfl

/-- Unfolding characterization of `HasCGProperty`. -/
@[grind =]
lemma hasCGProperty_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} :
    HasCGProperty G cG ↔
      0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s) ∧ ∀ t ≥ 0, G t t ≤ cG :=
  Iff.rfl

/-- Threshold nonnegativity $c_G \ge 0$ of `HasCGProperty`. -/
lemma HasCGProperty.nonneg {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasCGProperty G cG) : 0 ≤ cG :=
  h.1

/-- Strict comparison $t < s$ whenever $G(s, t) > c_G$ for $s, t \ge 0$. -/
lemma HasCGProperty.lt_of_gt {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasCGProperty G cG)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hgt : cG < G s t) : t < s :=
  h.2.1 s hs t ht hgt

/-- Diagonal bound $G(t, t) \le c_G$ for all $t \ge 0$. -/
lemma HasCGProperty.self_le {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasCGProperty G cG)
    {t : ℝ} (ht : 0 ≤ t) : G t t ≤ cG :=
  h.2.2 t ht

/-- Equivalence between strict `EReal` limit superior $\limsup u < c$ and existence of a real
strict upper bound $b < c$ eventually bounding $u$ above (avoiding `ℝ` `limsup` totalization
artifacts on unbounded-below sequences). -/
theorem ereal_limsup_lt_iff_exists_lt_eventually_le {α : Type*} {l : Filter α}
    {u : α → ℝ} {c : ℝ} :
    Filter.limsup (fun a ↦ (u a : EReal)) l < (c : EReal) ↔ ∃ b < c, ∀ᶠ a in l, u a ≤ b := by
  constructor
  · intro hlt
    obtain ⟨b, hLb, hbc⟩ := EReal.exists_between_coe_real hlt
    have hbc_r : b < c := EReal.coe_lt_coe_iff.mp hbc
    have hev : ∀ᶠ a in l, (u a : EReal) < (b : EReal) :=
      Filter.eventually_lt_of_limsup_lt hLb
    exact ⟨b, hbc_r, hev.mono fun a ha ↦ (EReal.coe_lt_coe_iff.mp ha).le⟩
  · rintro ⟨b, hbc, hev⟩
    have hle : Filter.limsup (fun a ↦ (u a : EReal)) l ≤ (b : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha)
    exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hbc)

/-- If a real sequence converges to $L < c$ along a filter $l$, then its `EReal` limit superior is
strictly below $(c : \mathrm{EReal})$. -/
theorem ereal_limsup_lt_of_tendsto {α : Type*} {l : Filter α} {u : α → ℝ} {L c : ℝ}
    (hu : Tendsto u l (𝓝 L)) (hLc : L < c) :
    Filter.limsup (fun a ↦ (u a : EReal)) l < (c : EReal) := by
  rw [ereal_limsup_lt_iff_exists_lt_eventually_le]
  refine ⟨(L + c) / 2, by linarith, ?_⟩
  exact (hu.eventually (Iio_mem_nhds (by linarith : L < (L + c) / 2))).mono fun _ ha ↦ le_of_lt ha

/-- An Argoubi–Samet–Vetro *simulation function* $\zeta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
satisfies $\zeta(t, s) < s - t$ for all $t, s > 0$, and $\limsup_{n\to\infty} \zeta(t_n, s_n) < 0$
(in $\mathrm{EReal}$) whenever $t_n, s_n > 0$ satisfy $\lim t_n = \lim s_n > 0$ and $t_n < s_n$. -/
@[expose]
def IsSimulationFunction (ζ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
    ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
      (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
      Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (0 : EReal)

/-- Explicit unfolding identity for `IsSimulationFunction`. -/
lemma isSimulationFunction_def (ζ : ℝ → ℝ → ℝ) :
    IsSimulationFunction ζ =
      ((∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (0 : EReal)) :=
  rfl

/-- Unfolding characterization of `IsSimulationFunction`. -/
@[grind =]
lemma isSimulationFunction_iff {ζ : ℝ → ℝ → ℝ} :
    IsSimulationFunction ζ ↔
      (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (0 : EReal) :=
  Iff.rfl

/-- Sequential eventual-bound characterization of `IsSimulationFunction`. -/
theorem isSimulationFunction_iff_eventually {ζ : ℝ → ℝ → ℝ} :
    IsSimulationFunction ζ ↔
      (∀ t > 0, ∀ s > 0, ζ t s < s - t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          ∃ b < (0 : ℝ), ∀ᶠ n in atTop, ζ (t n) (s n) ≤ b := by
  rw [isSimulationFunction_iff]
  simp only [← EReal.coe_zero, ereal_limsup_lt_iff_exists_lt_eventually_le]

/-- Strict subtractive bound $\zeta(t, s) < s - t$ for $t, s > 0$. -/
lemma IsSimulationFunction.lt_sub {ζ : ℝ → ℝ → ℝ} (hζ : IsSimulationFunction ζ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : ζ t s < s - t :=
  hζ.1 t ht s hs

/-- Extended-real `limsup` contraction bound for `IsSimulationFunction`. -/
lemma IsSimulationFunction.limsup_lt {ζ : ℝ → ℝ → ℝ} (hζ : IsSimulationFunction ζ)
    {t s : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hs : ∀ n, 0 < s n) {L : ℝ} (hL : 0 < L)
    (ht_lim : Tendsto t atTop (𝓝 L)) (hs_lim : Tendsto s atTop (𝓝 L)) (hlt : ∀ n, t n < s n) :
    Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (0 : EReal) :=
  hζ.2 t s ht hs ⟨L, hL, ht_lim, hs_lim⟩ hlt

/-- Eventually-strict negative upper bound on $\zeta(t_n, s_n)$ along positive sequences
converging to a common positive limit with $t_n < s_n$. -/
theorem IsSimulationFunction.eventually_le_of_tendsto {ζ : ℝ → ℝ → ℝ}
    (hζ : IsSimulationFunction ζ) {t s : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hs : ∀ n, 0 < s n)
    {L : ℝ} (hL : 0 < L) (ht_lim : Tendsto t atTop (𝓝 L)) (hs_lim : Tendsto s atTop (𝓝 L))
    (hlt : ∀ n, t n < s n) :
    ∃ b < (0 : ℝ), ∀ᶠ n in atTop, ζ (t n) (s n) ≤ b :=
  ereal_limsup_lt_iff_exists_lt_eventually_le.mp
    (by simpa using hζ.limsup_lt ht hs hL ht_lim hs_lim hlt)

/-- An Ansari–Işık–Radenović *$C_G$-simulation function* with respect to $G$ and threshold $c_G$:
$G$ is an Ansari $C$-class function having property $C_G$ at $c_G$, $\zeta(t, s) < G(s, t)$ for
all $t, s > 0$, and $\limsup_{n\to\infty} \zeta(t_n, s_n) < c_G$ (in $\mathrm{EReal}$) whenever
$t_n, s_n > 0$ satisfy $\lim t_n = \lim s_n > 0$ and $t_n < s_n$. -/
@[expose]
def IsCGSimulationFunction (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) : Prop :=
  IsCClassFunction G ∧ HasCGProperty G cG ∧ (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
    ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
      (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
      Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (cG : EReal)

/-- Explicit unfolding identity for `IsCGSimulationFunction`. -/
lemma isCGSimulationFunction_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) :
    IsCGSimulationFunction G cG ζ =
      (IsCClassFunction G ∧ HasCGProperty G cG ∧ (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (cG : EReal)) :=
  rfl

/-- Unfolding characterization of `IsCGSimulationFunction`. -/
@[grind =]
lemma isCGSimulationFunction_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} :
    IsCGSimulationFunction G cG ζ ↔
      IsCClassFunction G ∧ HasCGProperty G cG ∧ (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (cG : EReal) :=
  Iff.rfl

/-- Sequential eventual-bound characterization of `IsCGSimulationFunction`. -/
theorem isCGSimulationFunction_iff_eventually {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} :
    IsCGSimulationFunction G cG ζ ↔
      IsCClassFunction G ∧ HasCGProperty G cG ∧ (∀ t > 0, ∀ s > 0, ζ t s < G s t) ∧
        ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
          (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) → (∀ n, t n < s n) →
          ∃ b < cG, ∀ᶠ n in atTop, ζ (t n) (s n) ≤ b := by
  simp only [isCGSimulationFunction_iff, ereal_limsup_lt_iff_exists_lt_eventually_le]

/-- Extract the underlying $C$-class function property from `IsCGSimulationFunction`. -/
lemma IsCGSimulationFunction.isCClassFunction {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) : IsCClassFunction G :=
  hζ.1

/-- Extract property $C_G$ from `IsCGSimulationFunction`. -/
lemma IsCGSimulationFunction.hasCGProperty {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) : HasCGProperty G cG :=
  hζ.2.1

/-- Strict bound $\zeta(t, s) < G(s, t)$ for $t, s > 0$. -/
lemma IsCGSimulationFunction.lt_cClass {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ζ t s < G s t :=
  hζ.2.2.1 t ht s hs

/-- From $c_G \le \zeta(t, s)$ with $t, s > 0$, deduce $t < s$ via property $C_G$. -/
theorem IsCGSimulationFunction.lt_left_of_gt_cG {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hle : cG ≤ ζ t s) : t < s :=
  hζ.hasCGProperty.lt_of_gt hs.le ht.le (lt_of_le_of_lt hle (hζ.lt_cClass ht hs))

/-- Extended-real `limsup` contraction bound for `IsCGSimulationFunction`. -/
lemma IsCGSimulationFunction.limsup_lt {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) {t s : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hs : ∀ n, 0 < s n) {L : ℝ} (hL : 0 < L) (ht_lim : Tendsto t atTop (𝓝 L))
    (hs_lim : Tendsto s atTop (𝓝 L)) (hlt : ∀ n, t n < s n) :
    Filter.limsup (fun n ↦ (ζ (t n) (s n) : EReal)) atTop < (cG : EReal) :=
  hζ.2.2.2 t s ht hs ⟨L, hL, ht_lim, hs_lim⟩ hlt

/-- Eventually-strict upper bound $< c_G$ along positive sequences converging to a common positive
limit with $t_n < s_n$. -/
theorem IsCGSimulationFunction.eventually_le_of_tendsto {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ) {t s : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hs : ∀ n, 0 < s n) {L : ℝ} (hL : 0 < L) (ht_lim : Tendsto t atTop (𝓝 L))
    (hs_lim : Tendsto s atTop (𝓝 L)) (hlt : ∀ n, t n < s n) :
    ∃ b < cG, ∀ᶠ n in atTop, ζ (t n) (s n) ≤ b :=
  ereal_limsup_lt_iff_exists_lt_eventually_le.mp (hζ.limsup_lt ht hs hL ht_lim hs_lim hlt)

/-- Subtraction $(s, t) \mapsto s - t$ has property $C_G$ for every threshold $c_G \ge 0$. -/
theorem hasCGProperty_sub {cG : ℝ} (hcG : 0 ≤ cG) : HasCGProperty (fun s t : ℝ ↦ s - t) cG :=
  ⟨hcG, fun _ _ _ _ hgt ↦ by linarith, fun _ _ ↦ by linarith⟩

/-- For $G(s, t) = s - t$ and $c_G = 0$, $C_G$-simulation functions coincide identically with
ordinary simulation functions (`IsSimulationFunction`). -/
theorem isCGSimulationFunction_sub_zero_iff {ζ : ℝ → ℝ → ℝ} :
    IsCGSimulationFunction (fun s t : ℝ ↦ s - t) 0 ζ ↔ IsSimulationFunction ζ := by
  rw [isCGSimulationFunction_iff, isSimulationFunction_iff]
  simp only [EReal.coe_zero]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨isCClassFunction_sub, hasCGProperty_sub le_rfl, h1, h2⟩⟩

end SimulationFunctions

section SimulationWitnesses

open Filter
open scoped Topology

/-- Ansari's rational $C$-class function $(s, t) \mapsto s / (1 + t)$ has property $C_G$ at
$c_G = 1$. -/
theorem hasCGProperty_div_one_add_one :
    HasCGProperty (fun s t : ℝ ↦ s / (1 + t)) 1 := by
  refine ⟨zero_le_one, fun s _ t ht hgt ↦ ?_, fun t ht ↦ ?_⟩
  · have hpos : 0 < 1 + t := by linarith
    have hlt := (one_lt_div hpos).mp hgt
    linarith
  · have hpos : 0 < 1 + t := by linarith
    exact (div_le_one hpos).mpr (by linarith)

/-- Ansari's rational $C$-class function $(s, t) \mapsto s / (1 + t)$ fails property $C_G$ at
$c_G = 0$ because $1 / (1 + 1) = 1 / 2 > 0$. -/
theorem not_hasCGProperty_div_one_add_zero :
    ¬ HasCGProperty (fun s t : ℝ ↦ s / (1 + t)) 0 := fun h ↦ by
  have hle := h.self_le zero_le_one
  norm_num at hle

/-- Every linear scaling difference $\zeta(t, s) = k s - t$ with $k < 1$ is a simulation function
(hence a $C_G$-simulation function for $G(s, t) = s - t$ and $c_G = 0$). -/
theorem isSimulationFunction_mul_sub {k : ℝ} (hk : k < 1) :
    IsSimulationFunction (fun t s : ℝ ↦ k * s - t) := by
  refine ⟨fun _ _ _ hs ↦ ?_, fun t s _ _ ⟨L, hL, ht_lim, hs_lim⟩ _ ↦ ?_⟩
  · nlinarith
  · exact ereal_limsup_lt_of_tendsto ((hs_lim.const_mul k).sub ht_lim) (by nlinarith)

/-- The rational-linear function $\zeta(t, s) = \frac{s}{s + 1} - t$ is a simulation function. -/
theorem isSimulationFunction_div_one_add_sub :
    IsSimulationFunction (fun t s : ℝ ↦ s / (s + 1) - t) := by
  refine ⟨fun _ _ s hs ↦ ?_, fun t s _ _ ⟨L, hL, ht_lim, hs_lim⟩ _ ↦ ?_⟩
  · have hpos : 0 < s + 1 := by linarith
    have hlt : s / (s + 1) < s := (div_lt_iff₀ hpos).mpr (by nlinarith)
    linarith
  · have hden : L + 1 ≠ 0 := by linarith
    have hlim : Tendsto (fun n ↦ s n / (s n + 1) - t n) atTop (𝓝 (L / (L + 1) - L)) :=
      (hs_lim.div (hs_lim.add tendsto_const_nhds) hden).sub ht_lim
    have hpos : 0 < L + 1 := by linarith
    have hlt : L / (L + 1) < L := (div_lt_iff₀ hpos).mpr (by nlinarith)
    exact ereal_limsup_lt_of_tendsto hlim (by linarith)

/-- The subtraction map $\zeta(t, s) = s - t$ is not a simulation function. -/
theorem not_isSimulationFunction_sub :
    ¬ IsSimulationFunction (fun t s : ℝ ↦ s - t) := fun h ↦
  lt_irrefl (0 : ℝ) (by simpa using h.lt_sub zero_lt_one zero_lt_one)

/-- Positive-threshold $C_G$-simulation witness: $\zeta(t, s) = \frac{s}{1 + t} - \frac{1}{10}$
is a $C_G$-simulation function for $G(s, t) = \frac{s}{1 + t}$ with strictly positive threshold
$c_G = 1 > 0$. -/
theorem isCGSimulationFunction_div_one_add_sub_one :
    IsCGSimulationFunction (fun s t : ℝ ↦ s / (1 + t)) 1
      (fun t s : ℝ ↦ s / (1 + t) - 1 / 10) := by
  refine ⟨?_, hasCGProperty_div_one_add_one, fun _ _ _ _ ↦ by linarith,
    fun t s _ _ ⟨L, hL, ht_lim, hs_lim⟩ _ ↦ ?_⟩
  · simpa using isCClassFunction_div_one_add_rpow zero_lt_one
  · have hden : 1 + L ≠ 0 := by linarith
    have hlim : Tendsto (fun n ↦ s n / (1 + t n) - 1 / 10) atTop
        (𝓝 (L / (1 + L) - 1 / 10)) :=
      (hs_lim.div (tendsto_const_nhds.add ht_lim) hden).sub tendsto_const_nhds
    have hpos : 0 < 1 + L := by linarith
    have hle : L / (1 + L) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    exact ereal_limsup_lt_of_tendsto hlim (by linarith)

/-- The $c_G = 1$ simulation function $\zeta(t, s) = \frac{s}{1 + t} - \frac{1}{10}$ is not an
ordinary ($c_G = 0$) simulation function: at $(t, s) = (1, 1)$, $\frac{1}{2} - \frac{1}{10} >
1 - 1$. -/
theorem not_isSimulationFunction_div_one_add_sub_one :
    ¬ IsSimulationFunction (fun t s : ℝ ↦ s / (1 + t) - 1 / 10) := fun h ↦ by
  have hlt := h.lt_sub zero_lt_one zero_lt_one
  norm_num at hlt

/-- Non-vacuity witness with $c_G > 0$: there exist a $C$-class function $G$, a strictly positive
threshold $c_G > 0$, and a function $\zeta$ forming a $C_G$-simulation function that is not an
ordinary simulation function. -/
theorem exists_isCGSimulationFunction_pos :
    ∃ (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ),
      0 < cG ∧ IsCGSimulationFunction G cG ζ ∧ ¬ IsSimulationFunction ζ :=
  ⟨fun s t ↦ s / (1 + t), 1, fun t s ↦ s / (1 + t) - 1 / 10,
    zero_lt_one, isCGSimulationFunction_div_one_add_sub_one,
    not_isSimulationFunction_div_one_add_sub_one⟩

end SimulationWitnesses
