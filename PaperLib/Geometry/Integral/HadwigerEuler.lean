module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.Convex.Segment

/-!
# Hadwiger Euler Characteristic on the 1D and 2D Convex Rings

Construction (under standard Lean axioms) of Hadwiger's Euler characteristic on
$\mathcal{R}(\mathbb{R})$ and
$\mathcal{R}(\mathbb{R}^2)$ (`EuclideanSpace ℝ (Fin 2)`) via Groemer--Hadwiger vertical-sweep
inclusion--exclusion: left-jump step functional (`leftJumpSum`), inclusion--exclusion on indicator
functions (`indicator_biUnion_eq_sum_powerset`), polymorphic convex ring (`IsConvexRing`,
`IsConvexRing1D`, `IsConvexRing2D`), 1D Euler characteristic (`eulerChar1D`) with connected
component count (`eulerChar1D_eq_ncard_connectedComponents`), canonical planar rectangle/grid
helpers (`planarPt`, `closedRect`, `unitSquare`, `bottomEdge`, `leftEdge`, `lBoundary`,
`gridCorner`), and 2D Hadwiger Euler characteristic (`hadwigerEuler`) with nerve identity,
valuation additivity, rigid-motion invariance, L-boundary evaluation, and sweep-jump upper bounds.

## Main declarations

- `HasLeftLim`, `leftJump`, `HasFiniteLeftJumps`, `leftJumpSum`, `nonemptyIndicator`
- `indicator_biUnion_eq_sum_powerset`, `IsConvexRing`, `IsConvexRing1D`, `IsConvexRing2D`
- `eulerChar1D`, `eulerChar1D_union_add_inter`, `eulerChar1D_biUnion_eq_nerve`,
  `eulerChar1D_nonneg_of_isClosed`, `eulerChar1D_eq_ncard_connectedComponents`
- `planarPt`, `closedRect`, `unitSquare`, `bottomEdge`, `leftEdge`, `lBoundary`, `gridCorner`
- `slice2D`, `sliceEuler`, `hadwigerEuler`, `hadwigerEuler_union_add_inter`,
  `hadwigerEuler_biUnion_eq_nerve`, `hadwigerEuler_vadd`,
  `hadwigerEuler_image_linearIsometryEquiv`, `hadwigerEuler_image_affineIsometryEquiv`,
  `hadwigerEuler_inter_lBoundary`, `leftJump_sliceEuler_le_card_new`,
  `hadwigerEuler_biUnion_le_card`, `hadwigerEuler_biUnion_closedBall_le_card`
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise

/-! ### Section 1: Left-Jump Step Functional -/

section LeftJumpFunctional

/-- `f : ℝ → ℤ` has strict left limit `c` at `t` if `f = c` on `(t - δ, t)` for some `δ > 0`. -/
def HasLeftLim (f : ℝ → ℤ) (t : ℝ) (c : ℤ) : Prop :=
  ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, f s = c

lemma hasLeftLim_def (f : ℝ → ℤ) (t : ℝ) (c : ℤ) :
    HasLeftLim f t c ↔ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, f s = c := Iff.rfl

/-- `HasLeftLim` is equivalent to convergence along `𝓝[<] t` in discrete `ℤ`. -/
theorem hasLeftLim_iff_tendsto {f : ℝ → ℤ} {t : ℝ} {c : ℤ} :
    HasLeftLim f t c ↔ Tendsto f (𝓝[<] t) (𝓝 c) := by
  rw [hasLeftLim_def, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff,
    Metric.eventually_nhds_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun s hs hlt ↦ h s ⟨?_, hlt⟩⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun s ⟨h1, h2⟩ ↦ h ?_ h2⟩⟩
  · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hs; linarith
  · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2)]; linarith

theorem HasLeftLim.leftLim_eq {f : ℝ → ℤ} {t : ℝ} {c : ℤ} (h : HasLeftLim f t c) :
    Function.leftLim f t = c := leftLim_eq_of_tendsto (hasLeftLim_iff_tendsto.mp h)

theorem hasLeftLim_const (c : ℤ) (t : ℝ) : HasLeftLim (fun _ ↦ c) t c :=
  ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩

theorem HasLeftLim.add {f g : ℝ → ℤ} {t : ℝ} {a b : ℤ}
    (hf : HasLeftLim f t a) (hg : HasLeftLim g t b) : HasLeftLim (fun s ↦ f s + g s) t (a + b) :=
  hasLeftLim_iff_tendsto.mpr ((hasLeftLim_iff_tendsto.mp hf).add (hasLeftLim_iff_tendsto.mp hg))

theorem HasLeftLim.smul {f : ℝ → ℤ} {t : ℝ} {a : ℤ} (c : ℤ) (hf : HasLeftLim f t a) :
    HasLeftLim (fun s ↦ c * f s) t (c * a) :=
  let ⟨δ, hδ, hf⟩ := hf; ⟨δ, hδ, fun s hs ↦ by dsimp only; rw [hf s hs]⟩

theorem HasLeftLim.neg {f : ℝ → ℤ} {t : ℝ} {a : ℤ} (hf : HasLeftLim f t a) :
    HasLeftLim (fun s ↦ -f s) t (-a) := by simpa using hf.smul (-1)

theorem HasLeftLim.translate {f : ℝ → ℤ} {t v : ℝ} {c : ℤ} (hf : HasLeftLim f (t - v) c) :
    HasLeftLim (fun s ↦ f (s - v)) t c :=
  let ⟨δ, hδ, hf⟩ := hf; ⟨δ, hδ, fun s hs ↦ hf (s - v) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- Left jump of `f : ℝ → ℤ` at `t`: `f t - Function.leftLim f t`. -/
noncomputable def leftJump (f : ℝ → ℤ) (t : ℝ) : ℤ := f t - Function.leftLim f t

lemma leftJump_def (f : ℝ → ℤ) (t : ℝ) : leftJump f t = f t - Function.leftLim f t := rfl

@[simp] theorem leftJump_const (c : ℤ) (t : ℝ) : leftJump (fun _ ↦ c) t = 0 := by
  rw [leftJump_def, (hasLeftLim_const c t).leftLim_eq, sub_self]

@[simp, grind =] theorem leftJump_zero (t : ℝ) : leftJump (0 : ℝ → ℤ) t = 0 := leftJump_const 0 t

theorem leftJump_add {f g : ℝ → ℤ} {t : ℝ} {a b : ℤ}
    (hf : HasLeftLim f t a) (hg : HasLeftLim g t b) :
    leftJump (fun s ↦ f s + g s) t = leftJump f t + leftJump g t := by
  simp only [leftJump_def, hf.leftLim_eq, hg.leftLim_eq, (hf.add hg).leftLim_eq]; ring

theorem leftJump_smul {f : ℝ → ℤ} {t : ℝ} {a : ℤ} (c : ℤ) (hf : HasLeftLim f t a) :
    leftJump (fun s ↦ c * f s) t = c * leftJump f t := by
  simp only [leftJump_def, hf.leftLim_eq, (hf.smul c).leftLim_eq]; ring

theorem leftJump_neg {f : ℝ → ℤ} {t : ℝ} {a : ℤ} (hf : HasLeftLim f t a) :
    leftJump (fun s ↦ -f s) t = -leftJump f t := by simpa using leftJump_smul (-1) hf

theorem leftJump_translate (f : ℝ → ℤ) (t v : ℝ) :
    leftJump (fun s ↦ f (s - v)) t = leftJump f (t - v) := by
  simp only [leftJump_def]
  by_cases h : ∃ c, HasLeftLim f (t - v) c
  · rcases h with ⟨c, hc⟩; rw [hc.leftLim_eq, hc.translate.leftLim_eq]
  · have h₁ : ¬∃ c, Tendsto f (𝓝[<] (t - v)) (𝓝 c) :=
      fun ⟨c, hc⟩ ↦ h ⟨c, hasLeftLim_iff_tendsto.mpr hc⟩
    have h₂ : ¬∃ c, Tendsto (fun s ↦ f (s - v)) (𝓝[<] t) (𝓝 c) := fun ⟨c, hc⟩ ↦
      let ⟨δ, hδ, hll⟩ := hasLeftLim_iff_tendsto.mpr hc
      h ⟨c, δ, hδ, fun s hs ↦ by simpa using hll (s + v) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    rw [leftLim_eq_of_not_tendsto f h₁, leftLim_eq_of_not_tendsto (fun s ↦ f (s - v)) h₂]

/-- Predicate that `f : ℝ → ℤ` has a strict left limit everywhere and finitely many jumps. -/
def HasFiniteLeftJumps (f : ℝ → ℤ) : Prop :=
  (∀ t : ℝ, ∃ c : ℤ, HasLeftLim f t c) ∧ (Function.support (leftJump f)).Finite

lemma hasFiniteLeftJumps_def (f : ℝ → ℤ) :
    HasFiniteLeftJumps f ↔
      (∀ t : ℝ, ∃ c : ℤ, HasLeftLim f t c) ∧ (Function.support (leftJump f)).Finite := Iff.rfl

theorem hasFiniteLeftJumps_const (c : ℤ) : HasFiniteLeftJumps (fun _ : ℝ ↦ c) :=
  ⟨fun t ↦ ⟨c, hasLeftLim_const c t⟩, by
    rw [show Function.support (leftJump (fun _ ↦ c)) = ∅ by ext; simp]; exact Set.finite_empty⟩

theorem hasFiniteLeftJumps_zero : HasFiniteLeftJumps (0 : ℝ → ℤ) := hasFiniteLeftJumps_const 0

theorem HasFiniteLeftJumps.add {f g : ℝ → ℤ} (hf : HasFiniteLeftJumps f)
    (hg : HasFiniteLeftJumps g) : HasFiniteLeftJumps (fun s ↦ f s + g s) := by
  refine ⟨fun t ↦ let ⟨a, ha⟩ := hf.1 t; let ⟨b, hb⟩ := hg.1 t; ⟨a + b, ha.add hb⟩,
    (hf.2.union hg.2).subset fun t ht ↦ ?_⟩
  obtain ⟨_, ha⟩ := hf.1 t; obtain ⟨_, hb⟩ := hg.1 t
  simp only [Function.mem_support, ne_eq, leftJump_add ha hb] at ht
  by_contra h; simp only [Set.mem_union, Function.mem_support, not_or, not_ne_iff] at h
  exact ht (by rw [h.1, h.2, add_zero])

theorem HasFiniteLeftJumps.smul {f : ℝ → ℤ} (c : ℤ) (hf : HasFiniteLeftJumps f) :
    HasFiniteLeftJumps (fun s ↦ c * f s) :=
  ⟨fun t ↦ let ⟨a, ha⟩ := hf.1 t; ⟨c * a, ha.smul c⟩, hf.2.subset fun t ht ↦ by
    obtain ⟨_, ha⟩ := hf.1 t; simp only [Function.mem_support, ne_eq, leftJump_smul c ha] at ht ⊢
    exact fun h0 ↦ ht (by rw [h0, mul_zero])⟩

theorem HasFiniteLeftJumps.neg {f : ℝ → ℤ} (hf : HasFiniteLeftJumps f) :
    HasFiniteLeftJumps (fun s ↦ -f s) := by simpa using hf.smul (-1)

theorem hasFiniteLeftJumps_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℤ)
    (hF : ∀ i ∈ s, HasFiniteLeftJumps (F i)) : HasFiniteLeftJumps (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFiniteLeftJumps_const 0
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Total left-jump sum `∑ᶠ t : ℝ, leftJump f t` of `f : ℝ → ℤ`. -/
noncomputable def leftJumpSum (f : ℝ → ℤ) : ℤ := ∑ᶠ t : ℝ, leftJump f t

lemma leftJumpSum_def (f : ℝ → ℤ) : leftJumpSum f = ∑ᶠ t : ℝ, leftJump f t := rfl

@[simp, grind =] theorem leftJumpSum_zero : leftJumpSum (0 : ℝ → ℤ) = 0 := by simp [leftJumpSum_def]

@[simp] theorem leftJumpSum_const (c : ℤ) : leftJumpSum (fun _ : ℝ ↦ c) = 0 := by
  simp [leftJumpSum_def]

theorem leftJumpSum_add {f g : ℝ → ℤ} (hf : HasFiniteLeftJumps f) (hg : HasFiniteLeftJumps g) :
    leftJumpSum (fun s ↦ f s + g s) = leftJumpSum f + leftJumpSum g := by
  rw [leftJumpSum_def, leftJumpSum_def, leftJumpSum_def,
    show leftJump (fun s ↦ f s + g s) = fun t ↦ leftJump f t + leftJump g t from
      funext fun t ↦ let ⟨_, ha⟩ := hf.1 t; let ⟨_, hb⟩ := hg.1 t; leftJump_add ha hb]
  exact finsum_add_distrib hf.2 hg.2

theorem leftJumpSum_smul {f : ℝ → ℤ} (c : ℤ) (hf : HasFiniteLeftJumps f) :
    leftJumpSum (fun s ↦ c * f s) = c * leftJumpSum f := by
  rw [leftJumpSum_def, leftJumpSum_def, show leftJump (fun s ↦ c * f s) = fun t ↦ c * leftJump f t
    from funext fun t ↦ let ⟨_, ha⟩ := hf.1 t; leftJump_smul c ha]
  simpa [smul_eq_mul] using (smul_finsum c (f := leftJump f)).symm

theorem leftJumpSum_neg {f : ℝ → ℤ} (hf : HasFiniteLeftJumps f) :
    leftJumpSum (fun s ↦ -f s) = -leftJumpSum f := by simpa using leftJumpSum_smul (-1) hf

theorem leftJumpSum_sub {f g : ℝ → ℤ} (hf : HasFiniteLeftJumps f) (hg : HasFiniteLeftJumps g) :
    leftJumpSum (fun s ↦ f s - g s) = leftJumpSum f - leftJumpSum g := by
  rw [show (fun s ↦ f s - g s) = fun s ↦ f s + -g s from funext fun _ ↦ sub_eq_add_neg _ _,
    leftJumpSum_add hf hg.neg, leftJumpSum_neg hg, ← sub_eq_add_neg]

theorem leftJumpSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℤ)
    (hF : ∀ i ∈ s, HasFiniteLeftJumps (F i)) :
    leftJumpSum (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, leftJumpSum (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha, leftJumpSum_add (hF a (Finset.mem_insert_self a s))
        (hasFiniteLeftJumps_finset_sum s F (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))),
      Finset.sum_insert ha, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

theorem leftJumpSum_translate (f : ℝ → ℤ) (v : ℝ) :
    leftJumpSum (fun s ↦ f (s - v)) = leftJumpSum f := by
  simp only [leftJumpSum_def, leftJump_translate]; exact finsum_comp_equiv (Equiv.subRight v)

theorem leftJumpSum_of_eq_zero_of_ne {f : ℝ → ℤ} {t₀ : ℝ} (h : ∀ t ≠ t₀, f t = 0) :
    leftJumpSum f = f t₀ := by
  have hll : ∀ t, leftJump f t = if t = t₀ then f t₀ else 0 := fun t ↦ by
    have h0 : HasLeftLim f t 0 := by
      by_cases ht : t ≤ t₀
      · exact ⟨1, zero_lt_one, fun s hs ↦ h s (by linarith [hs.2])⟩
      · exact ⟨t - t₀, sub_pos.mpr (lt_of_not_ge ht), fun s hs ↦ h s (by linarith [hs.1])⟩
    rw [leftJump_def, h0.leftLim_eq, sub_zero]; split_ifs with ht
    · rw [ht]
    · exact h t ht
  rw [leftJumpSum_def, funext hll, finsum_eq_single _ t₀ (fun t ht ↦ by simp [ht])]; simp

private lemma hasLeftLim_indicator_Icc {a b : ℝ} (t : ℝ) :
    HasLeftLim ((Set.Icc a b).indicator (fun _ ↦ (1 : ℤ))) t
      (if a < t ∧ t ≤ b then 1 else 0) := by
  by_cases hta : t ≤ a
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hta)]
    exact ⟨1, zero_lt_one, fun s hs ↦ Set.indicator_of_notMem (fun h ↦ by linarith [hs.2, h.1]) _⟩
  · push Not at hta
    by_cases htb : t ≤ b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hta, htb⟩ h]
      exact ⟨t - a, sub_pos.mpr hta, fun s hs ↦ by
        have hm : s ∈ Set.Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact Set.indicator_of_mem hm _⟩
    · push Not at htb
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr htb)]
      exact ⟨t - b, sub_pos.mpr htb, fun s hs ↦
        Set.indicator_of_notMem (fun h ↦ by linarith [hs.1, h.2]) _⟩

theorem leftJump_indicator_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    leftJump ((Set.Icc a b).indicator (fun _ ↦ (1 : ℤ))) t = if t = a then 1 else 0 := by
  rw [leftJump_def, (hasLeftLim_indicator_Icc (a := a) (b := b) t).leftLim_eq]
  by_cases hmem : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hmem]
    by_cases hteq : t = a
    · subst hteq; simp
    · simp [lt_of_le_of_ne hmem.1 (Ne.symm hteq), hmem.2, hteq]
  · rw [Set.indicator_of_notMem hmem]
    have hnot : ¬(a < t ∧ t ≤ b) := fun h ↦ hmem ⟨h.1.le, h.2⟩
    have hne : t ≠ a := fun h ↦ hmem (by rw [h]; exact ⟨le_rfl, hab⟩)
    simp [hnot, hne]

theorem hasFiniteLeftJumps_indicator_Icc {a b : ℝ} (hab : a ≤ b) :
    HasFiniteLeftJumps ((Set.Icc a b).indicator (fun _ ↦ (1 : ℤ))) :=
  ⟨fun t ↦ ⟨_, hasLeftLim_indicator_Icc t⟩, (Set.finite_singleton a).subset fun t ht ↦ by
    simp only [Function.mem_support, leftJump_indicator_Icc hab, ne_eq] at ht
    by_contra hne; exact ht (ite_eq_right_iff.mpr fun h ↦ absurd h hne)⟩

theorem leftJumpSum_indicator_Icc {a b : ℝ} (hab : a ≤ b) :
    leftJumpSum ((Set.Icc a b).indicator (fun _ ↦ (1 : ℤ))) = 1 := by
  rw [leftJumpSum_def, show leftJump ((Set.Icc a b).indicator (fun _ ↦ (1 : ℤ))) =
      fun t ↦ if t = a then 1 else 0 from funext (leftJump_indicator_Icc hab),
    finsum_eq_single _ a (fun t ht ↦ by simp [ht])]; simp

/-- Negative witness: `1_ℤ` fails `HasFiniteLeftJumps` since `leftJump = 1` at every `n : ℤ`. -/
theorem not_hasFiniteLeftJumps_indicator_int_range :
    ¬HasFiniteLeftJumps ((Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℤ))) := by
  intro ⟨_, hfin⟩
  refine Set.infinite_range_of_injective Int.cast_injective (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  have hll : HasLeftLim ((Set.range ((↑) : ℤ → ℝ)).indicator (fun _ ↦ (1 : ℤ))) (n : ℝ) 0 :=
    ⟨1, zero_lt_one, fun s hs ↦ Set.indicator_of_notMem (by
      rintro ⟨m, rfl⟩
      have h1 : n - 1 < m := by exact_mod_cast hs.1
      have h2 : m < n := by exact_mod_cast hs.2
      omega) _⟩
  simp only [Function.mem_support, leftJump_def, hll.leftLim_eq, sub_zero,
    Set.indicator_of_mem (Set.mem_range_self n)]
  decide

end LeftJumpFunctional

/-! ### Section 2: Inclusion–Exclusion and Polymorphic Convex Ring -/

section InclusionExclusionAndConvexRing

/-- Classical indicator returning `1` when `S` is nonempty and `0` when `S` is empty. -/
noncomputable def nonemptyIndicator {α : Type*} (S : Set α) : ℤ :=
  @ite ℤ S.Nonempty (Classical.propDecidable _) 1 0

lemma nonemptyIndicator_def {α : Type*} (S : Set α) :
    nonemptyIndicator S = @ite ℤ S.Nonempty (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem nonemptyIndicator_empty {α : Type*} :
    nonemptyIndicator (∅ : Set α) = 0 := by simp [nonemptyIndicator_def]

theorem nonemptyIndicator_of_nonempty {α : Type*} {S : Set α} (h : S.Nonempty) :
    nonemptyIndicator S = 1 := by
  classical rw [nonemptyIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem nonemptyIndicator_of_not_nonempty {α : Type*} {S : Set α} (h : ¬S.Nonempty) :
    nonemptyIndicator S = 0 := by
  classical rw [nonemptyIndicator_def]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma nonemptyIndicator_congr {α β : Type*} {S : Set α} {T : Set β}
    (h : S.Nonempty ↔ T.Nonempty) : nonemptyIndicator S = nonemptyIndicator T := by
  by_cases hT : T.Nonempty
  · rw [nonemptyIndicator_of_nonempty (h.mpr hT), nonemptyIndicator_of_nonempty hT]
  · rw [nonemptyIndicator_of_not_nonempty (mt h.mp hT), nonemptyIndicator_of_not_nonempty hT]

theorem powerset_filter_nonempty_eq_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    s.powerset.filter Finset.Nonempty = s.powerset.erase ∅ := by
  ext I; simp [Finset.ne_empty_iff_nonempty, and_comm]

/-- Pointwise inclusion--exclusion identity on integer-valued indicator functions. -/
theorem indicator_biUnion_eq_sum_powerset {α ι : Type*} (s : Finset ι) (F : ι → Set α) (x : α) :
    (⋃ i ∈ s, F i).indicator (fun _ ↦ (1 : ℤ)) x =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * (⋂ i ∈ I, F i).indicator (fun _ ↦ (1 : ℤ)) x := by
  classical
  have hprod : ∏ i ∈ s, (1 - (F i).indicator (fun _ ↦ (1 : ℤ)) x) =
      1 - (⋃ i ∈ s, F i).indicator (fun _ ↦ (1 : ℤ)) x := by
    by_cases hx : x ∈ ⋃ i ∈ s, F i
    · rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      rw [Set.indicator_of_mem hx, sub_self,
        Finset.prod_eq_zero hi (by rw [Set.indicator_of_mem hxi, sub_self])]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact Finset.prod_eq_one fun i hi ↦ by
        rw [Set.indicator_of_notMem (fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)), sub_zero]
  have hexp : ∏ i ∈ s, (1 - (F i).indicator (fun _ ↦ (1 : ℤ)) x) =
      ∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card * (⋂ i ∈ I, F i).indicator (fun _ ↦ (1 : ℤ)) x := by
    rw [show (fun i ↦ 1 - (F i).indicator (fun _ ↦ (1 : ℤ)) x) =
        fun i ↦ -(F i).indicator (fun _ ↦ (1 : ℤ)) x + 1 from funext fun _ ↦ by ring,
      Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    congr 1; by_cases hx : x ∈ ⋂ i ∈ I, F i
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (Set.mem_iInter₂.mp hx i hi) _
    · rw [Set.indicator_of_notMem hx]
      have ⟨i, hi, hxi⟩ : ∃ i ∈ I, x ∉ F i := by
        by_contra h; push Not at h; exact hx (Set.mem_iInter₂.mpr h)
      exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hxi _)
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s),
    ← powerset_filter_nonempty_eq_erase] at hexp
  have h0 : (-1 : ℤ) ^ (∅ : Finset ι).card * (⋂ i ∈ (∅ : Finset ι), F i).indicator
      (fun _ ↦ (1 : ℤ)) x = 1 := by simp
  have hflip : ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * (⋂ i ∈ I, F i).indicator (fun _ ↦ (1 : ℤ)) x =
      -(∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ I.card * (⋂ i ∈ I, F i).indicator (fun _ ↦ (1 : ℤ)) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [pow_succ]; ring
  linarith

private lemma indicator_union_add_inter {α : Type*} (A B : Set α) (x : α) :
    (A ∪ B).indicator (fun _ ↦ (1 : ℤ)) x + (A ∩ B).indicator (fun _ ↦ (1 : ℤ)) x =
      A.indicator (fun _ ↦ (1 : ℤ)) x + B.indicator (fun _ ↦ (1 : ℤ)) x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma biInter_isCompact_convex {E ι : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommMonoid E] [Module ℝ E] {s I : Finset ι} {F : ι → Set E}
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i))
    (hI : I ∈ s.powerset.filter Finset.Nonempty) :
    IsCompact (⋂ i ∈ I, F i) ∧ Convex ℝ (⋂ i ∈ I, F i) := by
  rcases Finset.mem_filter.mp hI with ⟨hIpow, i₀, hi₀⟩
  have hsub := Finset.mem_powerset.mp hIpow
  exact ⟨(hF i₀ (hsub hi₀)).1.of_isClosed_subset
      (isClosed_biInter fun i hi ↦ (hF i (hsub hi)).1.isClosed) (Set.biInter_subset_of_mem hi₀),
    convex_iInter fun i ↦ convex_iInter fun hi ↦ (hF i (hsub hi)).2⟩

/-- The convex ring $\mathcal{R}(E)$ of finite unions of compact convex subsets of `E`. -/
def IsConvexRing {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (K : Set E) : Prop :=
  ∃ s : Finset (Set E), (∀ C ∈ s, IsCompact C ∧ Convex ℝ C) ∧ K = ⋃ C ∈ s, C

lemma isConvexRing_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (K : Set E) : IsConvexRing K ↔
      ∃ s : Finset (Set E), (∀ C ∈ s, IsCompact C ∧ Convex ℝ C) ∧ K = ⋃ C ∈ s, C := Iff.rfl

/-- One-dimensional convex ring $\mathcal{R}(\mathbb{R})$. -/
abbrev IsConvexRing1D (K : Set ℝ) : Prop := IsConvexRing K

/-- Two-dimensional convex ring $\mathcal{R}(\mathbb{R}^2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev IsConvexRing2D (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop := IsConvexRing K

section ConvexRingBasic
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
theorem isConvexRing_empty : IsConvexRing (∅ : Set E) := ⟨∅, by simp, by simp⟩

theorem isConvexRing_of_isCompact_convex {C : Set E} (hc : IsCompact C) (hcv : Convex ℝ C) :
    IsConvexRing C := ⟨{C}, by simpa using And.intro hc hcv, by simp⟩

theorem isConvexRing_singleton (x : E) : IsConvexRing ({x} : Set E) :=
  isConvexRing_of_isCompact_convex isCompact_singleton (convex_singleton x)

theorem IsConvexRing.isCompact {K : Set E} (hK : IsConvexRing K) : IsCompact K :=
  let ⟨s, hs, h⟩ := hK; h ▸ s.isCompact_biUnion fun C hC ↦ (hs C hC).1

theorem IsConvexRing.isClosed [T2Space E] {K : Set E} (hK : IsConvexRing K) : IsClosed K :=
  hK.isCompact.isClosed

theorem IsConvexRing.union {A B : Set E} (hA : IsConvexRing A) (hB : IsConvexRing B) :
    IsConvexRing (A ∪ B) := by
  classical rcases hA with ⟨s, hs, rfl⟩; rcases hB with ⟨t, ht, rfl⟩
  exact ⟨s ∪ t, fun C hC ↦ (Finset.mem_union.mp hC).elim (hs C) (ht C),
    by ext; simp [or_and_right, exists_or]⟩

theorem IsConvexRing.inter [T2Space E] {A B : Set E} (hA : IsConvexRing A) (hB : IsConvexRing B) :
    IsConvexRing (A ∩ B) := by
  classical rcases hA with ⟨s, hs, rfl⟩; rcases hB with ⟨t, ht, rfl⟩
  refine ⟨(s ×ˢ t).image (fun p ↦ p.1 ∩ p.2), ?_, by ext x; simp; aesop⟩
  rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨⟨C, D⟩, hCD, rfl⟩
  rcases Finset.mem_product.mp hCD with ⟨hC, hD⟩
  exact ⟨(hs C hC).1.inter_right (ht D hD).1.isClosed, (hs C hC).2.inter (ht D hD).2⟩

theorem isConvexRing_biUnion {ι : Type*} (s : Finset ι) (F : ι → Set E)
    (hF : ∀ i ∈ s, IsConvexRing (F i)) : IsConvexRing (⋃ i ∈ s, F i) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isConvexRing_empty
  | @insert a s _ ih =>
    rw [show (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i by ext; simp]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
end ConvexRingBasic

theorem IsConvexRing.vadd {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℝ E] {K : Set E} (hK : IsConvexRing K) (v : E) :
    IsConvexRing (v +ᵥ K) := by
  classical rcases hK with ⟨s, hs, rfl⟩
  refine ⟨s.image (fun C ↦ v +ᵥ C), ?_, by ext x; simp [Set.mem_vadd_set]; aesop⟩
  rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨C, hC, rfl⟩
  exact ⟨(hs C hC).1.vadd v, (hs C hC).2.translate v⟩

theorem IsConvexRing.image_affineIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexRing K) (e : E ≃ᵃⁱ[ℝ] E) : IsConvexRing (e '' K) := by
  classical rcases hK with ⟨s, hs, rfl⟩
  refine ⟨s.image (fun C ↦ e '' C), ?_, by ext x; simp; aesop⟩
  rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨C, hC, rfl⟩
  exact ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩

theorem IsConvexRing.image_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexRing K) (e : E ≃ₗᵢ[ℝ] E) : IsConvexRing (e '' K) :=
  hK.image_affineIsometryEquiv e.toAffineIsometryEquiv

theorem isConvexRing_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x : E) (r : ℝ) : IsConvexRing (Metric.closedBall x r) :=
  isConvexRing_of_isCompact_convex (isCompact_closedBall x r) (convex_closedBall x r)

theorem isConvexRing_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E) :
    IsConvexRing (segment ℝ p q) :=
  isConvexRing_of_isCompact_convex
    (by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)) (convex_segment p q)

end InclusionExclusionAndConvexRing

/-! ### Section 3: 1D Euler Characteristic `eulerChar1D` -/

section EulerChar1D

private lemma isCompact_convex_eq_Icc {C : Set ℝ} (hc : IsCompact C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) : C = Set.Icc (sInf C) (sSup C) :=
  Set.Subset.antisymm (fun _ hx ↦ ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩)
    (hcv.ordConnected.out (hc.sInf_mem hne) (hc.sSup_mem hne))

theorem isConvexRing1D_Icc (a b : ℝ) : IsConvexRing1D (Set.Icc a b) :=
  isConvexRing_of_isCompact_convex isCompact_Icc (convex_Icc a b)

theorem not_isConvexRing1D_Ioo_zero_one : ¬IsConvexRing1D (Set.Ioo (0 : ℝ) 1) := fun h ↦ by
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact Set.left_mem_Icc.mpr zero_le_one
  rw [h.isClosed.closure_eq] at h0; exact lt_irrefl 0 h0.1

/-- 1D Hadwiger Euler characteristic: total left-jump sum of `K.indicator 1`. -/
noncomputable def eulerChar1D (K : Set ℝ) : ℤ := leftJumpSum (K.indicator (fun _ ↦ (1 : ℤ)))

lemma eulerChar1D_def (K : Set ℝ) :
    eulerChar1D K = leftJumpSum (K.indicator (fun _ ↦ (1 : ℤ))) := rfl

@[simp, grind =] theorem eulerChar1D_empty : eulerChar1D (∅ : Set ℝ) = 0 := by
  simp [eulerChar1D_def]

theorem hasFiniteLeftJumps_indicator_of_isCompact_convex {C : Set ℝ}
    (hc : IsCompact C) (hcv : Convex ℝ C) : HasFiniteLeftJumps (C.indicator (fun _ ↦ (1 : ℤ))) := by
  by_cases hne : C.Nonempty
  · rw [isCompact_convex_eq_Icc hc hcv hne]
    exact hasFiniteLeftJumps_indicator_Icc (csInf_le_csSup hne hc.bddBelow hc.bddAbove)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simpa using hasFiniteLeftJumps_const 0

theorem eulerChar1D_of_isCompact_convex_nonempty {C : Set ℝ}
    (hc : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty) : eulerChar1D C = 1 := by
  rw [eulerChar1D_def, isCompact_convex_eq_Icc hc hcv hne]
  exact leftJumpSum_indicator_Icc (csInf_le_csSup hne hc.bddBelow hc.bddAbove)

theorem eulerChar1D_of_isCompact_convex {C : Set ℝ} (hc : IsCompact C) (hcv : Convex ℝ C) :
    eulerChar1D C = nonemptyIndicator C := by
  by_cases hne : C.Nonempty
  · rw [eulerChar1D_of_isCompact_convex_nonempty hc hcv hne, nonemptyIndicator_of_nonempty hne]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, eulerChar1D_empty, nonemptyIndicator_empty]

theorem eulerChar1D_Icc {a b : ℝ} (hab : a ≤ b) : eulerChar1D (Set.Icc a b) = 1 :=
  eulerChar1D_of_isCompact_convex_nonempty isCompact_Icc (convex_Icc a b) (Set.nonempty_Icc.mpr hab)

@[simp, grind =] theorem eulerChar1D_singleton (a : ℝ) : eulerChar1D ({a} : Set ℝ) = 1 :=
  eulerChar1D_of_isCompact_convex_nonempty isCompact_singleton (convex_singleton a)
    (Set.singleton_nonempty a)

theorem hasFiniteLeftJumps_indicator_of_isConvexRing1D {K : Set ℝ} (hK : IsConvexRing1D K) :
    HasFiniteLeftJumps (K.indicator (fun _ ↦ (1 : ℤ))) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show (⋃ C ∈ s, C).indicator (fun _ ↦ (1 : ℤ)) = fun x ↦
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * (⋂ C ∈ I, C).indicator (fun _ ↦ (1 : ℤ)) x from
      funext (indicator_biUnion_eq_sum_powerset s id)]
  exact hasFiniteLeftJumps_finset_sum _ _ fun I hI ↦
    let ⟨hc, hcv⟩ := biInter_isCompact_convex hs hI
    (hasFiniteLeftJumps_indicator_of_isCompact_convex hc hcv).smul _

/-- Exact indexed Nerve / inclusion--exclusion formula for `eulerChar1D`. -/
theorem eulerChar1D_biUnion_eq_nerve {ι : Type*} (s : Finset ι) (F : ι → Set ℝ)
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    eulerChar1D (⋃ i ∈ s, F i) = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ i ∈ I, F i) := by
  rw [eulerChar1D_def, show (⋃ i ∈ s, F i).indicator (fun _ ↦ (1 : ℤ)) = fun x ↦
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * (⋂ i ∈ I, F i).indicator (fun _ ↦ (1 : ℤ)) x from
      funext (indicator_biUnion_eq_sum_powerset s F), leftJumpSum_finset_sum]
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hc, hcv⟩ := biInter_isCompact_convex hF hI
    rw [leftJumpSum_smul _ (hasFiniteLeftJumps_indicator_of_isCompact_convex hc hcv)]
    exact congrArg _ (eulerChar1D_of_isCompact_convex hc hcv)
  · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex hF hI
    exact (hasFiniteLeftJumps_indicator_of_isCompact_convex hc hcv).smul _

theorem eulerChar1D_sUnion_eq_nerve (s : Finset (Set ℝ))
    (hs : ∀ C ∈ s, IsCompact C ∧ Convex ℝ C) : eulerChar1D (⋃ C ∈ s, C) =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ C ∈ I, C) :=
  eulerChar1D_biUnion_eq_nerve s id hs

/-- Valuation additivity of `eulerChar1D` on `IsConvexRing1D`. -/
theorem eulerChar1D_union_add_inter {A B : Set ℝ} (hA : IsConvexRing1D A) (hB : IsConvexRing1D B) :
    eulerChar1D (A ∪ B) + eulerChar1D (A ∩ B) = eulerChar1D A + eulerChar1D B := by
  simp only [eulerChar1D_def]
  rw [← leftJumpSum_add (hasFiniteLeftJumps_indicator_of_isConvexRing1D (hA.union hB))
        (hasFiniteLeftJumps_indicator_of_isConvexRing1D (hA.inter hB)),
      ← leftJumpSum_add (hasFiniteLeftJumps_indicator_of_isConvexRing1D hA)
        (hasFiniteLeftJumps_indicator_of_isConvexRing1D hB)]
  exact congrArg leftJumpSum (funext (indicator_union_add_inter A B))

theorem eulerChar1D_union_of_disjoint {A B : Set ℝ} (hA : IsConvexRing1D A) (hB : IsConvexRing1D B)
    (hd : Disjoint A B) : eulerChar1D (A ∪ B) = eulerChar1D A + eulerChar1D B := by
  have h := eulerChar1D_union_add_inter hA hB
  rw [hd.inter_eq, eulerChar1D_empty, add_zero] at h; exact h

/-- Unconditional translation invariance of `eulerChar1D`. -/
theorem eulerChar1D_vadd (v : ℝ) (K : Set ℝ) : eulerChar1D (v +ᵥ K) = eulerChar1D K := by
  rw [eulerChar1D_def, eulerChar1D_def, show (v +ᵥ K).indicator (fun _ ↦ (1 : ℤ)) =
      fun s ↦ K.indicator (fun _ ↦ (1 : ℤ)) (s - v) from funext fun s ↦ by
        by_cases hs : s - v ∈ K
        · have hsv : s ∈ v +ᵥ K := ⟨s - v, hs, by simp⟩; simp [hs, hsv]
        · have hsv : s ∉ v +ᵥ K := fun ⟨y, hy, hyx⟩ ↦ hs (by simpa [← hyx] using hy)
          simp [hs, hsv], leftJumpSum_translate]

/-- Negation invariance of `eulerChar1D` on `IsConvexRing1D`. -/
theorem eulerChar1D_image_neg {K : Set ℝ} (hK : IsConvexRing1D K) :
    eulerChar1D (Neg.neg '' K) = eulerChar1D K := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [Set.image_iUnion₂, eulerChar1D_biUnion_eq_nerve s (fun C ↦ Neg.neg '' C) (fun C hC ↦
      ⟨(hs C hC).1.image continuous_neg, by simpa [Set.image_neg_eq_neg] using (hs C hC).2.neg⟩),
    eulerChar1D_sUnion_eq_nerve s hs]
  refine Finset.sum_congr rfl fun I _ ↦ congrArg _ (nonemptyIndicator_congr ?_)
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, Set.mem_iInter₂.mpr fun C hC ↦ by
      rcases Set.mem_iInter₂.mp hx C hC with ⟨y, hy, hyx⟩; rwa [show y = -x by linarith] at hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, Set.mem_iInter₂.mpr fun C hC ↦ ⟨x, Set.mem_iInter₂.mp hx C hC, rfl⟩⟩⟩

/-- For every closed set `K ⊆ ℝ`, `leftJump (1_K) t ∈ {0, 1}`. -/
theorem leftJump_indicator_mem_zero_one_of_isClosed {K : Set ℝ} (hK : IsClosed K) (t : ℝ) :
    leftJump (K.indicator (fun _ ↦ (1 : ℤ))) t = 0 ∨
      leftJump (K.indicator (fun _ ↦ (1 : ℤ))) t = 1 := by
  set f : ℝ → ℤ := K.indicator (fun _ ↦ (1 : ℤ))
  by_cases ht : t ∈ K
  · by_cases hlim : ∃ c, Tendsto f (𝓝[<] t) (𝓝 c)
    · rcases hlim with ⟨c, hc⟩
      have hll : HasLeftLim f t c := hasLeftLim_iff_tendsto.mpr hc
      rw [leftJump_def, hll.leftLim_eq]; rcases hll with ⟨δ, hδ, hδf⟩
      have hs := hδf (t - δ / 2) ⟨by linarith, by linarith⟩
      by_cases hm : t - δ / 2 ∈ K
      · left; simp [f, ht, show c = 1 by simpa [f, hm] using hs.symm]
      · right; simp [f, ht, show c = 0 by simpa [f, hm] using hs.symm]
    · left; rw [leftJump_def, leftLim_eq_of_not_tendsto f hlim, sub_self]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl t ht
    have hll : HasLeftLim f t 0 := ⟨ε, hε, fun s hs ↦ Set.indicator_of_notMem
      (hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1]))) _⟩
    left; rw [leftJump_def, hll.leftLim_eq, sub_zero]; exact Set.indicator_of_notMem ht _

theorem eulerChar1D_nonneg_of_isClosed {K : Set ℝ} (hK : IsClosed K) : 0 ≤ eulerChar1D K :=
  finsum_nonneg fun t ↦ by
    rcases leftJump_indicator_mem_zero_one_of_isClosed hK t with h | h <;> linarith

theorem eulerChar1D_nonneg {K : Set ℝ} (hK : IsConvexRing1D K) : 0 ≤ eulerChar1D K :=
  eulerChar1D_nonneg_of_isClosed hK.isClosed

theorem eulerChar1D_union_le {A B : Set ℝ} (hA : IsConvexRing1D A) (hB : IsConvexRing1D B) :
    eulerChar1D (A ∪ B) ≤ eulerChar1D A + eulerChar1D B := by
  linarith [eulerChar1D_union_add_inter hA hB, eulerChar1D_nonneg (hA.inter hB)]

theorem eulerChar1D_eq_ncard_jumpSupport {K : Set ℝ} (hK : IsConvexRing1D K) :
    eulerChar1D K =
      ((Function.support (leftJump (K.indicator (fun _ ↦ (1 : ℤ))))).ncard : ℤ) := by
  classical
  have hfin := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hK).2
  rw [eulerChar1D_def, leftJumpSum_def, finsum_eq_sum _ hfin]
  have h1 : ∀ t ∈ hfin.toFinset, leftJump (K.indicator (fun _ ↦ (1 : ℤ))) t = 1 := fun t ht ↦
    (leftJump_indicator_mem_zero_one_of_isClosed hK.isClosed t).resolve_left (by simpa using ht)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, hfin.coe_toFinset]

private lemma mem_jumpSupport_iff_of_isConvexRing1D {K : Set ℝ} (hK : IsConvexRing1D K) {t : ℝ} :
    t ∈ Function.support (leftJump (K.indicator (fun _ ↦ (1 : ℤ)))) ↔
      t ∈ K ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, s ∉ K := by
  constructor
  · intro ht
    have h1 := (leftJump_indicator_mem_zero_one_of_isClosed hK.isClosed t).resolve_left ht
    obtain ⟨c, hc⟩ := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hK).1 t
    rw [leftJump_def, hc.leftLim_eq] at h1; rcases hc with ⟨δ, hδ, hδf⟩
    have htc : t ∈ K := by
      by_contra hnot
      have h0 : K.indicator (fun _ ↦ (1 : ℤ)) t = 0 := Set.indicator_of_notMem hnot _
      have hcs := hδf (t - δ / 2) ⟨by linarith, by linarith⟩
      by_cases hm : t - δ / 2 ∈ K <;> simp [hm] at hcs <;> omega
    have hc0 : c = 0 := by rw [Set.indicator_of_mem htc] at h1; omega
    exact ⟨htc, δ, hδ, fun s hs hsm ↦ by
      have := hδf s hs; rw [Set.indicator_of_mem hsm, hc0] at this; norm_num at this⟩
  · rintro ⟨htK, δ, hδ, hgap⟩
    have hll : HasLeftLim (K.indicator (fun _ ↦ (1 : ℤ))) t 0 :=
      ⟨δ, hδ, fun s hs ↦ Set.indicator_of_notMem (hgap s hs) _⟩
    simp [Function.mem_support, leftJump_def, hll.leftLim_eq, htK]

private lemma ordConnected_gap_absurd {M K : Set ℝ} (hord : M.OrdConnected) (hsub : M ⊆ K)
    {u v δ : ℝ} (hu : u ∈ M) (hv : v ∈ M) (hlt : u < v) (hδ : 0 < δ)
    (hgap : ∀ s ∈ Set.Ioo (v - δ) v, s ∉ K) : False := by
  let m : ℝ := (max u (v - δ / 2) + v) / 2
  have h1 : u ≤ max u (v - δ / 2) := le_max_left _ _
  have h2 : v - δ / 2 ≤ max u (v - δ / 2) := le_max_right _ _
  have h3 : max u (v - δ / 2) < v := max_lt hlt (by linarith)
  exact hgap m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    (hsub (hord.out hu hv ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩))

/-- For `K ∈ IsConvexRing1D`, `eulerChar1D K` equals the number of connected components of `K`. -/
theorem eulerChar1D_eq_ncard_connectedComponents {K : Set ℝ} (hK : IsConvexRing1D K) :
    eulerChar1D K = ({M : Set ℝ | ∃ x ∈ K, M = connectedComponentIn K x}.ncard : ℤ) := by
  classical
  set J := Function.support (leftJump (K.indicator (fun _ ↦ (1 : ℤ))))
  have hfin : J.Finite := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hK).2
  rw [eulerChar1D_eq_ncard_jumpSupport hK]
  have himg : {M : Set ℝ | ∃ x ∈ K, M = connectedComponentIn K x} =
      (fun y ↦ connectedComponentIn K y) '' J := by
    ext M; constructor
    · rintro ⟨x, hx, rfl⟩
      have hM_cl : IsClosed (connectedComponentIn K x) := closure_subset_iff_isClosed.mp <|
        isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hx))
          (closure_minimal (connectedComponentIn_subset K x) hK.isClosed)
      have hM_cp := hK.isCompact.of_isClosed_subset hM_cl (connectedComponentIn_subset K x)
      set a := sInf (connectedComponentIn K x)
      have haM : a ∈ connectedComponentIn K x := hM_cp.sInf_mem ⟨x, mem_connectedComponentIn hx⟩
      have haK : a ∈ K := connectedComponentIn_subset K x haM
      have ha_eq : connectedComponentIn K a = connectedComponentIn K x :=
        (connectedComponentIn_eq haM).symm
      refine ⟨a, (mem_jumpSupport_iff_of_isConvexRing1D hK).mpr ?_, ha_eq⟩
      obtain ⟨c, δ, hδ, hδf⟩ := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hK).1 a
      have hc0 : c = 0 := by
        by_contra hne
        have hsub : Set.Ioc (a - δ) a ⊆ K := fun s ⟨h1, h2⟩ ↦ by
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact haK
          · by_contra hsn; have := hδf s ⟨h1, hlt⟩
            rw [Set.indicator_of_notMem hsn] at this; exact hne this.symm
        have hmem : a - δ / 2 ∈ connectedComponentIn K x := by
          rw [← ha_eq]; exact (isPreconnected_Ioc.subset_connectedComponentIn ⟨by linarith, le_rfl⟩
            hsub) ⟨by linarith, by linarith⟩
        linarith [csInf_le hM_cp.bddBelow hmem]
      exact ⟨haK, δ, hδ, fun s hs hsm ↦ by
        have := hδf s hs; rw [Set.indicator_of_mem hsm, hc0] at this; norm_num at this⟩
    · rintro ⟨y, hyJ, rfl⟩; exact ⟨y, ((mem_jumpSupport_iff_of_isConvexRing1D hK).mp hyJ).1, rfl⟩
  have habs : ∀ {u v}, u ∈ J → v ∈ J → connectedComponentIn K u = connectedComponentIn K v →
      u < v → False := fun hu hv heq hlt ↦ by
    obtain ⟨hvK, δ, hδ, hgap⟩ := (mem_jumpSupport_iff_of_isConvexRing1D hK).mp hv
    have huK := ((mem_jumpSupport_iff_of_isConvexRing1D hK).mp hu).1
    exact ordConnected_gap_absurd isPreconnected_connectedComponentIn.ordConnected
      (connectedComponentIn_subset K _) (heq ▸ mem_connectedComponentIn huK)
      (mem_connectedComponentIn hvK) hlt hδ hgap
  have hinj : Set.InjOn (fun y ↦ connectedComponentIn K y) J := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact habs hy₁ hy₂ heq hlt
    · exact habs hy₂ hy₁ heq.symm hlt
  rw [himg, ← hfin.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (by simpa [hfin.coe_toFinset] using hinj), ← Set.ncard_coe_finset,
    hfin.coe_toFinset]

end EulerChar1D

/-! ### Section 4: Planar Geometry Helpers -/

section PlanarGeometry

/-- Canonical point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

lemma planarPt_def (x y : ℝ) : planarPt x y = !₂[x, y] := rfl

@[simp, grind =] theorem planarPt_apply_zero (x y : ℝ) : planarPt x y 0 = x := rfl

@[simp, grind =] theorem planarPt_apply_one (x y : ℝ) : planarPt x y 1 = y := rfl

@[simp, grind =] theorem planarPt_eta (p : EuclideanSpace ℝ (Fin 2)) :
    planarPt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl

@[continuity, fun_prop] theorem continuous_planarPt :
    Continuous (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) := by
  rw [show (fun q : ℝ × ℝ ↦ planarPt q.1 q.2) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun q : ℝ × ℝ ↦ ![q.1, q.2]) by
    ext q i; fin_cases i <;> rfl]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedRect (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d}

lemma closedRect_def (a b c d : ℝ) :
    closedRect a b c d = {p | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} := rfl

@[simp, grind =] theorem mem_closedRect {a b c d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedRect a b c d ↔ a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d := Iff.rfl

theorem isCompact_closedRect (a b c d : ℝ) : IsCompact (closedRect a b c d) := by
  rw [show closedRect a b c d =
      (fun q : ℝ × ℝ ↦ planarPt q.1 q.2) '' (Set.Icc a b ×ˢ Set.Icc c d) by
    ext p; exact ⟨fun hp ↦ ⟨(p 0, p 1), ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩, planarPt_eta p⟩,
      fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸ ⟨hx.1, hx.2, hy.1, hy.2⟩⟩]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_planarPt

theorem convex_closedRect (a b c d : ℝ) : Convex ℝ (closedRect a b c d) := by
  rw [show closedRect a b c d =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Set.Icc a b) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' Set.Icc c d) by
    ext p; simp [closedRect, and_assoc]]
  exact ((convex_Icc a b).linear_preimage _).inter ((convex_Icc c d).linear_preimage _)

theorem isConvexRing2D_closedRect (a b c d : ℝ) : IsConvexRing2D (closedRect a b c d) :=
  isConvexRing_of_isCompact_convex (isCompact_closedRect a b c d) (convex_closedRect a b c d)

/-- Closed unit grid square `[k.1, k.1 + 1] × [k.2, k.2 + 1]`. -/
def unitSquare (k : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (k.1 : ℝ) ((k.1 : ℝ) + 1) (k.2 : ℝ) ((k.2 : ℝ) + 1)

lemma unitSquare_def (k : ℤ × ℤ) :
    unitSquare k = closedRect (k.1 : ℝ) ((k.1 : ℝ) + 1) (k.2 : ℝ) ((k.2 : ℝ) + 1) := rfl

/-- Closed bottom edge `[k.1, k.1 + 1] × {k.2}` of `unitSquare k`. -/
def bottomEdge (k : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (k.1 : ℝ) ((k.1 : ℝ) + 1) (k.2 : ℝ) (k.2 : ℝ)

lemma bottomEdge_def (k : ℤ × ℤ) :
    bottomEdge k = closedRect (k.1 : ℝ) ((k.1 : ℝ) + 1) (k.2 : ℝ) (k.2 : ℝ) := rfl

/-- Closed left edge `{k.1} × [k.2, k.2 + 1]` of `unitSquare k`. -/
def leftEdge (k : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect (k.1 : ℝ) (k.1 : ℝ) (k.2 : ℝ) ((k.2 : ℝ) + 1)

lemma leftEdge_def (k : ℤ × ℤ) :
    leftEdge k = closedRect (k.1 : ℝ) (k.1 : ℝ) (k.2 : ℝ) ((k.2 : ℝ) + 1) := rfl

/-- L-shaped lower-left boundary `Ĉ_k = bottomEdge k ∪ leftEdge k`. -/
def lBoundary (k : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) := bottomEdge k ∪ leftEdge k

lemma lBoundary_def (k : ℤ × ℤ) : lBoundary k = bottomEdge k ∪ leftEdge k := rfl

/-- Lower-left corner `(k.1, k.2)` of `unitSquare k`. -/
def gridCorner (k : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := planarPt (k.1 : ℝ) (k.2 : ℝ)

lemma gridCorner_def (k : ℤ × ℤ) : gridCorner k = planarPt (k.1 : ℝ) (k.2 : ℝ) := rfl

lemma bottomEdge_inter_leftEdge (k : ℤ × ℤ) : bottomEdge k ∩ leftEdge k = {gridCorner k} := by
  ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, bottomEdge, leftEdge, mem_closedRect]
  refine ⟨fun ⟨⟨_, _, h3, h4⟩, ⟨h5, h6, _, _⟩⟩ ↦ ?_, fun h ↦ by subst h; simp [gridCorner]⟩
  ext i; fin_cases i <;> [exact le_antisymm h6 h5; exact le_antisymm h4 h3]

theorem isConvexRing2D_unitSquare (k : ℤ × ℤ) : IsConvexRing2D (unitSquare k) :=
  isConvexRing2D_closedRect _ _ _ _

theorem isConvexRing2D_bottomEdge (k : ℤ × ℤ) : IsConvexRing2D (bottomEdge k) :=
  isConvexRing2D_closedRect _ _ _ _

theorem isConvexRing2D_leftEdge (k : ℤ × ℤ) : IsConvexRing2D (leftEdge k) :=
  isConvexRing2D_closedRect _ _ _ _

theorem isConvexRing2D_lBoundary (k : ℤ × ℤ) : IsConvexRing2D (lBoundary k) :=
  (isConvexRing2D_bottomEdge k).union (isConvexRing2D_leftEdge k)

theorem isConvexRing2D_biUnion_closedBall (ω : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsConvexRing2D (⋃ x ∈ ω, Metric.closedBall x r) :=
  isConvexRing_biUnion ω _ fun x _ ↦ isConvexRing_closedBall x r

/-- Negative witness: the open unit ball is not closed, hence not in `IsConvexRing2D`. -/
theorem not_isConvexRing2D_ball :
    ¬IsConvexRing2D (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  have hmem : planarPt 1 0 ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 : ℝ) ≠ 0)]
    simp [Metric.mem_closedBall, EuclideanSpace.norm_eq, planarPt]
  rw [h.isClosed.closure_eq] at hmem
  simp [Metric.mem_ball, EuclideanSpace.norm_eq, planarPt] at hmem

end PlanarGeometry

/-! ### Section 5: 2D Hadwiger Euler Characteristic `hadwigerEuler` -/

section HadwigerEuler

/-- Vertical slice `{y | (t, y) ∈ K}` of a planar set `K` along `x = t`. -/
def slice2D (K : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) : Set ℝ := {y | planarPt t y ∈ K}

lemma slice2D_def (K : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    slice2D K t = {y | planarPt t y ∈ K} := rfl

@[simp, grind =] theorem mem_slice2D {K : Set (EuclideanSpace ℝ (Fin 2))} {t y : ℝ} :
    y ∈ slice2D K t ↔ planarPt t y ∈ K := Iff.rfl

@[simp, grind =] theorem slice2D_empty (t : ℝ) : slice2D (∅ : Set _) t = ∅ := rfl

theorem slice2D_biUnion {ι : Type*} (s : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) : slice2D (⋃ i ∈ s, F i) t = ⋃ i ∈ s, slice2D (F i) t := by ext; simp

theorem slice2D_biInter {ι : Type*} (s : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (t : ℝ) : slice2D (⋂ i ∈ s, F i) t = ⋂ i ∈ s, slice2D (F i) t := by ext; simp

private lemma isometry_planarPt_snd (t : ℝ) : Isometry (fun y : ℝ ↦ planarPt t y) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [planarPt, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem isCompact_slice2D {C : Set (EuclideanSpace ℝ (Fin 2))} (hc : IsCompact C) (t : ℝ) :
    IsCompact (slice2D C t) := (isometry_planarPt_snd t).isClosedEmbedding.isCompact_preimage hc

theorem convex_slice2D {C : Set (EuclideanSpace ℝ (Fin 2))} (hcv : Convex ℝ C) (t : ℝ) :
    Convex ℝ (slice2D C t) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hpt : planarPt t (a * y₁ + b * y₂) = a • planarPt t y₁ + b • planarPt t y₂ := by
    ext i; fin_cases i
    · change t = a * t + b * t; linear_combination -t * hab
    · rfl
  change planarPt t (a * y₁ + b * y₂) ∈ C; rw [hpt]; exact hcv hy₁ hy₂ ha hb hab

theorem isConvexRing1D_slice2D {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexRing2D K)
    (t : ℝ) : IsConvexRing1D (slice2D K t) := by
  rcases hK with ⟨s, hs, rfl⟩; rw [slice2D_biUnion]
  exact isConvexRing_biUnion s (fun C ↦ slice2D C t) fun C hC ↦
    isConvexRing_of_isCompact_convex (isCompact_slice2D (hs C hC).1 t)
      (convex_slice2D (hs C hC).2 t)

theorem slice2D_vadd (v : EuclideanSpace ℝ (Fin 2)) (K : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    slice2D (v +ᵥ K) t = (v 1) +ᵥ slice2D K (t - v 0) := by
  ext y; simp only [mem_slice2D, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨p, hp, hpeq⟩ ↦ ⟨p 1, ?_, by simpa using congrArg (fun q ↦ q 1) hpeq⟩,
    fun ⟨z, hz, hzeq⟩ ↦ ⟨planarPt (t - v 0) z, hz, ?_⟩⟩
  · have h0 : v 0 + p 0 = t := by simpa using congrArg (fun q ↦ q 0) hpeq
    rwa [show planarPt (t - v 0) (p 1) = p by
      ext i; fin_cases i <;> [change t - v 0 = p 0; rfl]; linarith]
  · ext i; fin_cases i <;> [change v 0 + (t - v 0) = t; change v 1 + z = y] <;> linarith

/-- Vertical slice Euler characteristic `t ↦ eulerChar1D (slice2D K t)`. -/
noncomputable def sliceEuler (K : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) : ℤ :=
  eulerChar1D (slice2D K t)

lemma sliceEuler_def (K : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    sliceEuler K t = eulerChar1D (slice2D K t) := rfl

theorem sliceEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (t : ℝ) : sliceEuler C t =
      ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) t := by
  rw [sliceEuler_def,
    eulerChar1D_of_isCompact_convex (isCompact_slice2D hc t) (convex_slice2D hcv t)]
  by_cases hne : (slice2D C t).Nonempty
  · have ht : t ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C :=
      let ⟨y, hy⟩ := hne; ⟨planarPt t y, hy, rfl⟩
    rw [nonemptyIndicator_of_nonempty hne, Set.indicator_of_mem ht]
  · have ht : t ∉ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C := fun ⟨p, hp, h⟩ ↦
      hne ⟨p 1, by simpa [← h, planarPt_eta] using hp⟩
    rw [nonemptyIndicator_of_not_nonempty hne, Set.indicator_of_notMem ht]

private lemma isCompact_convex_projX {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) :
    IsCompact ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C) ∧
      Convex ℝ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C) :=
  ⟨hc.image (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous,
    hcv.linear_image (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap⟩

theorem hasFiniteLeftJumps_sliceEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) : HasFiniteLeftJumps (sliceEuler C) := by
  rw [show sliceEuler C =
      ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) from
    funext (sliceEuler_of_isCompact_convex hc hcv)]
  have ⟨hc', hcv'⟩ := isCompact_convex_projX hc hcv
  exact hasFiniteLeftJumps_indicator_of_isCompact_convex hc' hcv'

theorem sliceEuler_biUnion_eq_sum {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) (t : ℝ) :
    sliceEuler (⋃ i ∈ s, F i) t = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * sliceEuler (⋂ i ∈ I, F i) t := by
  rw [sliceEuler_def, slice2D_biUnion, eulerChar1D_biUnion_eq_nerve s (fun i ↦ slice2D (F i) t)
    fun i hi ↦ ⟨isCompact_slice2D (hF i hi).1 t, convex_slice2D (hF i hi).2 t⟩]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg _ ?_
  obtain ⟨hc, hcv⟩ := biInter_isCompact_convex hF hI
  rw [sliceEuler_def, eulerChar1D_of_isCompact_convex (isCompact_slice2D hc t)
    (convex_slice2D hcv t), slice2D_biInter]

theorem hasFiniteLeftJumps_sliceEuler {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) : HasFiniteLeftJumps (sliceEuler K) := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [show sliceEuler (⋃ C ∈ s, C) = fun t ↦ ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * sliceEuler (⋂ C ∈ I, C) t from
    funext (sliceEuler_biUnion_eq_sum s id hs)]
  exact hasFiniteLeftJumps_finset_sum _ _ fun I hI ↦
    let ⟨hc, hcv⟩ := biInter_isCompact_convex hs hI
    (hasFiniteLeftJumps_sliceEuler_of_isCompact_convex hc hcv).smul _

/-- 2D Hadwiger Euler characteristic via vertical-sweep left-jump sum. -/
noncomputable def hadwigerEuler (K : Set (EuclideanSpace ℝ (Fin 2))) : ℤ :=
  leftJumpSum (sliceEuler K)

lemma hadwigerEuler_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    hadwigerEuler K = leftJumpSum (sliceEuler K) := rfl

@[simp, grind =] theorem hadwigerEuler_empty :
    hadwigerEuler (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [hadwigerEuler_def, show sliceEuler ∅ = fun _ ↦ 0 from funext fun t ↦ by
    simp [sliceEuler_def], leftJumpSum_const]

theorem hadwigerEuler_of_isCompact_convex {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) : hadwigerEuler C = nonemptyIndicator C := by
  rw [hadwigerEuler_def, show sliceEuler C =
      ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' C).indicator (fun _ ↦ (1 : ℤ)) from
    funext (sliceEuler_of_isCompact_convex hc hcv), ← eulerChar1D_def]
  have ⟨hc', hcv'⟩ := isCompact_convex_projX hc hcv
  rw [eulerChar1D_of_isCompact_convex hc' hcv']
  by_cases hne : C.Nonempty
  · rw [nonemptyIndicator_of_nonempty (hne.image _), nonemptyIndicator_of_nonempty hne]
  · rw [nonemptyIndicator_of_not_nonempty (by simpa [Set.image_nonempty] using hne),
      nonemptyIndicator_of_not_nonempty hne]

theorem hadwigerEuler_of_isCompact_convex_nonempty {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty) : hadwigerEuler C = 1 := by
  rw [hadwigerEuler_of_isCompact_convex hc hcv, nonemptyIndicator_of_nonempty hne]

@[simp, grind =] theorem hadwigerEuler_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    hadwigerEuler ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 1 :=
  hadwigerEuler_of_isCompact_convex_nonempty isCompact_singleton (convex_singleton p)
    (Set.singleton_nonempty p)

theorem hadwigerEuler_closedBall (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    hadwigerEuler (Metric.closedBall x r) = 1 :=
  hadwigerEuler_of_isCompact_convex_nonempty (isCompact_closedBall x r) (convex_closedBall x r)
    (Metric.nonempty_closedBall.mpr hr)

theorem hadwigerEuler_closedRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    hadwigerEuler (closedRect a b c d) = 1 :=
  hadwigerEuler_of_isCompact_convex_nonempty (isCompact_closedRect a b c d)
    (convex_closedRect a b c d) ⟨planarPt a c, le_rfl, hab, le_rfl, hcd⟩

theorem hadwigerEuler_unitSquare (k : ℤ × ℤ) : hadwigerEuler (unitSquare k) = 1 :=
  hadwigerEuler_closedRect (by linarith) (by linarith)

/-- Exact indexed Nerve / inclusion--exclusion formula for `hadwigerEuler`. -/
theorem hadwigerEuler_biUnion_eq_nerve {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    hadwigerEuler (⋃ i ∈ s, F i) = ∑ I ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ i ∈ I, F i) := by
  rw [hadwigerEuler_def, funext (sliceEuler_biUnion_eq_sum s F hF), leftJumpSum_finset_sum]
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hc, hcv⟩ := biInter_isCompact_convex hF hI
    rw [leftJumpSum_smul _ (hasFiniteLeftJumps_sliceEuler_of_isCompact_convex hc hcv)]
    exact congrArg _ (hadwigerEuler_of_isCompact_convex hc hcv)
  · intro I hI; obtain ⟨hc, hcv⟩ := biInter_isCompact_convex hF hI
    exact (hasFiniteLeftJumps_sliceEuler_of_isCompact_convex hc hcv).smul _

theorem hadwigerEuler_sUnion_eq_nerve (s : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hs : ∀ C ∈ s, IsCompact C ∧ Convex ℝ C) : hadwigerEuler (⋃ C ∈ s, C) =
      ∑ I ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (I.card + 1) * nonemptyIndicator (⋂ C ∈ I, C) :=
  hadwigerEuler_biUnion_eq_nerve s id hs

/-- Valuation additivity of `hadwigerEuler` on `IsConvexRing2D`. -/
theorem hadwigerEuler_union_add_inter {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) :
    hadwigerEuler (A ∪ B) + hadwigerEuler (A ∩ B) = hadwigerEuler A + hadwigerEuler B := by
  simp only [hadwigerEuler_def]
  rw [← leftJumpSum_add (hasFiniteLeftJumps_sliceEuler (hA.union hB))
        (hasFiniteLeftJumps_sliceEuler (hA.inter hB)),
      ← leftJumpSum_add (hasFiniteLeftJumps_sliceEuler hA) (hasFiniteLeftJumps_sliceEuler hB)]
  exact congrArg leftJumpSum (funext fun t ↦
    eulerChar1D_union_add_inter (isConvexRing1D_slice2D hA t) (isConvexRing1D_slice2D hB t))

theorem hadwigerEuler_union_of_disjoint {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexRing2D A) (hB : IsConvexRing2D B) (hd : Disjoint A B) :
    hadwigerEuler (A ∪ B) = hadwigerEuler A + hadwigerEuler B := by
  have h := hadwigerEuler_union_add_inter hA hB
  rw [hd.inter_eq, hadwigerEuler_empty, add_zero] at h; exact h

/-- Unconditional translation invariance of `hadwigerEuler`. -/
theorem hadwigerEuler_vadd (v : EuclideanSpace ℝ (Fin 2))
    (K : Set (EuclideanSpace ℝ (Fin 2))) : hadwigerEuler (v +ᵥ K) = hadwigerEuler K := by
  rw [hadwigerEuler_def, hadwigerEuler_def,
    show sliceEuler (v +ᵥ K) = fun t ↦ sliceEuler K (t - v 0) from
      funext fun t ↦ by rw [sliceEuler_def, slice2D_vadd, eulerChar1D_vadd, ← sliceEuler_def],
    leftJumpSum_translate]

/-- Rigid-motion invariance of `hadwigerEuler` under affine isometric equivalences. -/
theorem hadwigerEuler_image_affineIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    hadwigerEuler (e '' K) = hadwigerEuler K := by
  rcases hK with ⟨s, hs, rfl⟩
  rw [Set.image_iUnion₂, hadwigerEuler_biUnion_eq_nerve s (fun C ↦ e '' C)
      (fun C hC ↦ ⟨(hs C hC).1.image e.continuous, (hs C hC).2.affine_image e.toAffineMap⟩),
    hadwigerEuler_sUnion_eq_nerve s hs]
  refine Finset.sum_congr rfl fun I _ ↦ congrArg _ (nonemptyIndicator_congr ?_)
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, Set.mem_iInter₂.mpr fun C hC ↦ by
      rcases Set.mem_iInter₂.mp hx C hC with ⟨y, hy, hyx⟩; simpa [← hyx] using hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, Set.mem_iInter₂.mpr fun C hC ↦ ⟨x, Set.mem_iInter₂.mp hx C hC, rfl⟩⟩⟩

theorem hadwigerEuler_image_linearIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    hadwigerEuler (e '' K) = hadwigerEuler K :=
  hadwigerEuler_image_affineIsometryEquiv hK e.toAffineIsometryEquiv

theorem hadwigerEuler_subset_verticalLine {K : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ}
    (hsub : K ⊆ {p | p 0 = c}) : hadwigerEuler K = eulerChar1D (slice2D K c) :=
  leftJumpSum_of_eq_zero_of_ne (t₀ := c) fun t ht ↦ by
    have : slice2D K t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ht (hsub hy)
    rw [sliceEuler_def, this, eulerChar1D_empty]

private noncomputable def planarSwap :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planarPt (p 1) (p 0)
  invFun p := planarPt (p 1) (p 0)
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [planarPt, add_comm]

theorem hadwigerEuler_subset_horizontalLine {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) {c : ℝ} (hsub : K ⊆ {p | p 1 = c}) :
    hadwigerEuler K = eulerChar1D {x : ℝ | planarPt x c ∈ K} := by
  rw [← hadwigerEuler_image_linearIsometryEquiv hK planarSwap,
    hadwigerEuler_subset_verticalLine (c := c) (by rintro _ ⟨p, hp, rfl⟩; exact hsub hp)]
  congr 1; ext x; simp only [mem_slice2D, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp, heq⟩ ↦ ?_, fun hx ↦ ⟨planarPt x c, hx, by ext i; fin_cases i <;> rfl⟩⟩
  rwa [show planarPt x c = p by
    ext i; fin_cases i <;>
      [exact (congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) heq).symm;
       exact (congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq).symm]]

/-- Exact 1D evaluation of `hadwigerEuler` on the L-shaped lower-left boundary `K ∩ lBoundary k`. -/
theorem hadwigerEuler_inter_lBoundary {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexRing2D K) (k : ℤ × ℤ) :
    hadwigerEuler (K ∩ lBoundary k) =
      eulerChar1D {x : ℝ | planarPt x (k.2 : ℝ) ∈ K ∧ (k.1 : ℝ) ≤ x ∧ x ≤ (k.1 : ℝ) + 1} +
      eulerChar1D {y : ℝ | planarPt (k.1 : ℝ) y ∈ K ∧ (k.2 : ℝ) ≤ y ∧ y ≤ (k.2 : ℝ) + 1} -
      K.indicator (fun _ ↦ (1 : ℤ)) (gridCorner k) := by
  have hadd := hadwigerEuler_union_add_inter (hK.inter (isConvexRing2D_bottomEdge k))
    (hK.inter (isConvexRing2D_leftEdge k))
  rw [← Set.inter_union_distrib_left, show bottomEdge k ∪ leftEdge k = lBoundary k from rfl,
    Set.inter_inter_inter_comm, Set.inter_self, bottomEdge_inter_leftEdge] at hadd
  have hbot : hadwigerEuler (K ∩ bottomEdge k) =
      eulerChar1D {x : ℝ | planarPt x (k.2 : ℝ) ∈ K ∧ (k.1 : ℝ) ≤ x ∧ x ≤ (k.1 : ℝ) + 1} := by
    rw [hadwigerEuler_subset_horizontalLine (hK.inter (isConvexRing2D_bottomEdge k))
      (c := (k.2 : ℝ)) (fun p ⟨_, _, _, h3, h4⟩ ↦ le_antisymm h4 h3)]
    congr 1; ext x; simp [bottomEdge]
  have hleft : hadwigerEuler (K ∩ leftEdge k) =
      eulerChar1D {y : ℝ | planarPt (k.1 : ℝ) y ∈ K ∧ (k.2 : ℝ) ≤ y ∧ y ≤ (k.2 : ℝ) + 1} := by
    rw [hadwigerEuler_subset_verticalLine (K := K ∩ leftEdge k) (c := (k.1 : ℝ))
      (fun p ⟨_, h1, h2, _, _⟩ ↦ le_antisymm h2 h1)]
    congr 1; ext y; simp [leftEdge]
  have hcor : hadwigerEuler (K ∩ {gridCorner k}) =
      K.indicator (fun _ ↦ (1 : ℤ)) (gridCorner k) := by
    by_cases hmem : gridCorner k ∈ K
    · rw [Set.indicator_of_mem hmem,
        show K ∩ {gridCorner k} = {gridCorner k} by ext p; simp [hmem], hadwigerEuler_singleton]
    · rw [Set.indicator_of_notMem hmem,
        show K ∩ {gridCorner k} = ∅ by ext p; simp [hmem], hadwigerEuler_empty]
  linarith

/-- Sweep-jump upper bound: at every vertical line `x = t`, `leftJump (sliceEuler (⋃ i ∈ s, F i)) t`
is at most the number of convex pieces whose leftmost `x`-coordinate equals `t`. -/
theorem leftJump_sliceEuler_le_card_new {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) (t : ℝ) :
    leftJump (sliceEuler (⋃ i ∈ s, F i)) t ≤
      (({i ∈ (s : Set ι) | (F i).Nonempty ∧
        sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' F i) = t}).ncard : ℤ) := by
  classical
  set K := ⋃ i ∈ s, F i
  have hK : IsConvexRing2D K := isConvexRing_biUnion s F fun i hi ↦
    isConvexRing_of_isCompact_convex (hF i hi).1 (hF i hi).2
  set S := slice2D K t; have hS : IsConvexRing1D S := isConvexRing1D_slice2D hK t
  obtain ⟨c, hc⟩ := (hasFiniteLeftJumps_sliceEuler hK).1 t
  rw [leftJump_def, hc.leftLim_eq]
  set Jfin := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hS).2; set J := Jfin.toFinset
  have hcardS : sliceEuler K t = (J.card : ℤ) := by
    rw [sliceEuler_def, eulerChar1D_eq_ncard_jumpSupport hS, ← Set.ncard_coe_finset,
      Jfin.coe_toFinset]
  let isOld : ℝ → Prop := fun y ↦ ∃ i ∈ s, planarPt t y ∈ F i ∧ ∃ p ∈ F i, p 0 < t
  set Jold := J.filter isOld; set Jnew := J.filter (fun y ↦ ¬isOld y)
  have hpart : J.card = Jold.card + Jnew.card := (Finset.card_filter_add_card_filter_not isOld).symm
  set NewT : Finset ι := s.filter fun i ↦ (F i).Nonempty ∧
    sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' F i) = t
  have hNew_ncard : ({i ∈ (s : Set ι) | (F i).Nonempty ∧
      sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' F i) = t}).ncard = NewT.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [NewT]
  have hnew_le : Jnew.card ≤ NewT.card := by
    by_cases hne : Jnew.Nonempty
    · have hex : ∀ y ∈ Jnew, ∃ i ∈ NewT, planarPt t y ∈ F i := fun y hy ↦ by
        rcases Set.mem_iUnion₂.mp ((mem_jumpSupport_iff_of_isConvexRing1D hS).mp
          (by simpa [J] using (Finset.mem_filter.mp hy).1)).1 with ⟨i, his, hyi⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨his, ⟨planarPt t y, hyi⟩, ?_⟩, hyi⟩
        have hproj := isCompact_convex_projX (hF i his).1 (hF i his).2
        refine le_antisymm (csInf_le hproj.1.bddBelow ⟨planarPt t y, hyi, rfl⟩)
          (le_csInf ⟨t, planarPt t y, hyi, rfl⟩ fun _ ⟨p, hp, hpe⟩ ↦ by
            by_contra hlt; push Not at hlt; subst hpe
            exact (Finset.mem_filter.mp hy).2 ⟨i, his, hyi, p, hp, hlt⟩)
      obtain ⟨y₀, hy₀⟩ := hne; obtain ⟨i₀, _, _⟩ := hex y₀ hy₀
      choose f hf using fun y ↦ show ∃ i : ι, y ∈ Jnew → i ∈ NewT ∧ planarPt t y ∈ F i from
        if hy : y ∈ Jnew then let ⟨i, h1, h2⟩ := hex y hy; ⟨i, fun _ ↦ ⟨h1, h2⟩⟩
        else ⟨i₀, fun h ↦ (hy h).elim⟩
      refine Finset.card_le_card_of_injOn f (fun y hy ↦ (hf y hy).1) fun y₁ hy₁ y₂ hy₂ heq ↦ ?_
      have habs : ∀ {u v}, u ∈ Jnew → v ∈ Jnew → f u = f v → u < v → False := by
        intro u v hu hv hfu hlt
        obtain ⟨_, δ, hδ, hgap⟩ := (mem_jumpSupport_iff_of_isConvexRing1D hS).mp
          (by simpa [J] using (Finset.mem_filter.mp hv).1)
        have his := (Finset.mem_filter.mp (hf u hu).1).1
        have hsub : slice2D (F (f u)) t ⊆ S := fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨f u, his, hz⟩
        exact ordConnected_gap_absurd (convex_slice2D (hF _ his).2 t).ordConnected hsub
          (hf u hu).2 (hfu ▸ (hf v hv).2) hlt hδ hgap
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact habs hy₁ hy₂ heq hlt
      · exact habs hy₂ hy₁ heq.symm hlt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hold_le : (Jold.card : ℤ) ≤ c := by
    have hg_ex : ∀ y : ℝ, ∃ g : ℝ, y ∈ Jold → g < y ∧ g ∉ S ∧ ∀ y' ∈ Jold, y' < y → y' < g := by
      intro y; by_cases hy : y ∈ Jold
      · obtain ⟨_, δ, hδ, hgap⟩ := (mem_jumpSupport_iff_of_isConvexRing1D hS).mp
          (by simpa [J] using (Finset.mem_filter.mp hy).1)
        set below := Jold.filter (fun y' ↦ y' < y)
        by_cases hb : below.Nonempty
        · have hmy : below.max' hb < y := (Finset.mem_filter.mp (below.max'_mem hb)).2
          exact ⟨max (y - δ / 2) ((below.max' hb + y) / 2), fun _ ↦
            ⟨max_lt (by linarith) (by linarith),
             hgap _ ⟨by linarith [le_max_left (y - δ / 2) ((below.max' hb + y) / 2)],
               max_lt (by linarith) (by linarith)⟩, fun y' hy' hlt ↦
               lt_of_lt_of_le (by linarith [below.le_max' y' (Finset.mem_filter.mpr ⟨hy', hlt⟩)])
                 (le_max_right _ _)⟩⟩
        · exact ⟨y - δ / 2, fun _ ↦ ⟨by linarith, hgap _ ⟨by linarith, by linarith⟩,
            fun y' hy' hlt ↦ (hb ⟨y', Finset.mem_filter.mpr ⟨hy', hlt⟩⟩).elim⟩⟩
      · exact ⟨0, fun h ↦ (hy h).elim⟩
    choose g hg using hg_ex
    have hev_c : ∀ᶠ s' in 𝓝[<] t, sliceEuler K s' = c := by
      have := hasLeftLim_iff_tendsto.mp hc; rwa [nhds_discrete, tendsto_pure] at this
    have hev_y : ∀ y ∈ Jold, ∀ᶠ s' in 𝓝[<] t, g y ∉ slice2D K s' ∧
        ∃ z ∈ slice2D K s', g y < z ∧ ∀ y' ∈ Jold, y < y' → z < g y' := by
      intro y hy; obtain ⟨hg_lt, hg_not, _⟩ := hg y hy
      have hev1 : ∀ᶠ s' in 𝓝[<] t, g y ∉ slice2D K s' :=
        (((continuous_planarPt.comp (continuous_id.prodMk continuous_const)).continuousAt
          (x := t)).tendsto.mono_left nhdsWithin_le_nhds) (hK.isClosed.isOpen_compl.mem_nhds hg_not)
      obtain ⟨i, his, hyi, q, hq, hqlt⟩ := (Finset.mem_filter.mp hy).2
      let segY : ℝ → ℝ := fun s' ↦ (1 - (t - s') / (t - q 0)) * y + ((t - s') / (t - q 0)) * q 1
      have hseg_t : Tendsto segY (𝓝[<] t) (𝓝 y) := by
        have hct : Continuous segY := by fun_prop
        simpa [segY] using (hct.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
      have hev_hi : ∀ᶠ s' in 𝓝[<] t, ∀ y' ∈ Jold, y < y' → segY s' < g y' :=
        Jold.eventually_all.mpr fun y' hy' ↦ if hlt : y < y' then
          (hseg_t.eventually (Iio_mem_nhds ((hg y' hy').2.2 y hy hlt))).mono fun _ h _ ↦ h
        else Eventually.of_forall fun _ h ↦ (hlt h).elim
      filter_upwards [hev1, nhdsWithin_le_nhds (Ioi_mem_nhds hqlt), self_mem_nhdsWithin,
        hseg_t.eventually (Ioi_mem_nhds hg_lt), hev_hi] with s' hs1 hqs hst hlo hhi
      refine ⟨hs1, segY s', ?_, hlo, hhi⟩
      set lam : ℝ := (t - s') / (t - q 0)
      have hpt : planarPt s' (segY s') = (1 - lam) • planarPt t y + lam • q := by
        ext k; fin_cases k
        · change s' = (1 - lam) * t + lam * q 0
          dsimp only [lam]; field_simp [show t - q 0 ≠ 0 by linarith]; ring
        · rfl
      change planarPt s' (segY s') ∈ K; rw [hpt]
      exact Set.mem_iUnion₂.mpr ⟨i, his, (hF i his).2 hyi hq
        (by rw [sub_nonneg, div_le_one (sub_pos.mpr hqlt)]; linarith [hqs.out])
        (div_nonneg (sub_nonneg.mpr hst.out.le) (sub_nonneg.mpr hqlt.le)) (by ring)⟩
    obtain ⟨s', hs'_c, hs'_all⟩ := (hev_c.and (Jold.eventually_all.mpr hev_y)).exists
    have hS' : IsConvexRing1D (slice2D K s') := isConvexRing1D_slice2D hK s'
    set J'fin := (hasFiniteLeftJumps_indicator_of_isConvexRing1D hS').2; set J' := J'fin.toFinset
    have hcardS' : (J'.card : ℤ) = c := by
      rw [← hs'_c, sliceEuler_def, eulerChar1D_eq_ncard_jumpSupport hS',
        ← Set.ncard_coe_finset, J'fin.coe_toFinset]
    let aFn : ℝ → ℝ := fun y ↦ sInf (slice2D K s' ∩ Set.Ici (g y))
    have ha_prop : ∀ y ∈ Jold, aFn y ∈ J' ∧ g y < aFn y ∧ ∀ y' ∈ Jold, y < y' → aFn y < g y' := by
      intro y hy; obtain ⟨hgnot, z, hzS', hgz, hz_hi⟩ := hs'_all y hy
      set A := slice2D K s' ∩ Set.Ici (g y)
      have hA_cp : IsCompact A := hS'.isCompact.inter_right isClosed_Ici
      have haA : aFn y ∈ A := hA_cp.sInf_mem ⟨z, hzS', hgz.le⟩
      have hgt : g y < aFn y := lt_of_le_of_ne haA.2 (fun h ↦ hgnot (h ▸ haA.1))
      refine ⟨?_, hgt, fun y' hy' hlt ↦ lt_of_le_of_lt (csInf_le hA_cp.bddBelow ⟨hzS', hgz.le⟩)
        (hz_hi y' hy' hlt)⟩
      rw [Set.Finite.mem_toFinset, mem_jumpSupport_iff_of_isConvexRing1D hS']
      refine ⟨haA.1, aFn y - g y, sub_pos.mpr hgt, fun u hu huS' ↦ ?_⟩
      linarith [csInf_le hA_cp.bddBelow ⟨huS', Set.mem_Ici.mpr (by linarith [hu.1])⟩, hu.2]
    have hle_card : Jold.card ≤ J'.card :=
      Finset.card_le_card_of_injOn aFn (fun y hy ↦ (ha_prop y hy).1) fun y₁ hy₁ y₂ hy₂ heq ↦ by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
        · linarith [(ha_prop y₁ hy₁).2.2 y₂ hy₂ hlt, (ha_prop y₂ hy₂).2.1, heq]
        · linarith [(ha_prop y₂ hy₂).2.2 y₁ hy₁ hlt, (ha_prop y₁ hy₁).2.1, heq]
    omega
  omega

/-- General upper bound: `hadwigerEuler (⋃ i ∈ s, F i) ≤ s.card` for compact convex `F i`. -/
theorem hadwigerEuler_biUnion_le_card {ι : Type*} (s : Finset ι)
    (F : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hF : ∀ i ∈ s, IsCompact (F i) ∧ Convex ℝ (F i)) :
    hadwigerEuler (⋃ i ∈ s, F i) ≤ (s.card : ℤ) := by
  classical
  have hK : IsConvexRing2D (⋃ i ∈ s, F i) := isConvexRing_biUnion s F fun i hi ↦
    isConvexRing_of_isCompact_convex (hF i hi).1 (hF i hi).2
  have hfin := (hasFiniteLeftJumps_sliceEuler hK).2
  rw [hadwigerEuler_def, leftJumpSum_def, finsum_eq_sum _ hfin]
  let piece : ℝ → Finset ι := fun t ↦ s.filter fun i ↦
    (F i).Nonempty ∧ sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' F i) = t
  have hle : ∀ t ∈ hfin.toFinset,
      leftJump (sliceEuler (⋃ i ∈ s, F i)) t ≤ (piece t).card := fun t _ ↦ by
    have h := leftJump_sliceEuler_le_card_new s F hF t
    rwa [show ({i ∈ (s : Set ι) | (F i).Nonempty ∧
        sInf ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) '' F i) = t}).ncard = (piece t).card by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [piece]] at h
  calc ∑ t ∈ hfin.toFinset, leftJump (sliceEuler (⋃ i ∈ s, F i)) t
      ≤ ∑ t ∈ hfin.toFinset, ((piece t).card : ℤ) := Finset.sum_le_sum hle
    _ = ((∑ t ∈ hfin.toFinset, (piece t).card : ℕ) : ℤ) := by push_cast; rfl
    _ ≤ (s.card : ℤ) := by
        exact_mod_cast (show (∑ t ∈ hfin.toFinset, (piece t).card) ≤ s.card by
          rw [← Finset.card_biUnion]
          · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
          · intro t₁ _ t₂ _ hne; exact Finset.disjoint_left.mpr fun i h1 h2 ↦
              hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))

/-- Disk-union upper bound: `hadwigerEuler (⋃ x ∈ ω, closedBall x r) ≤ ω.card`. -/
theorem hadwigerEuler_biUnion_closedBall_le_card (ω : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    hadwigerEuler (⋃ x ∈ ω, Metric.closedBall x r) ≤ (ω.card : ℤ) :=
  hadwigerEuler_biUnion_le_card ω (fun x ↦ Metric.closedBall x r)
    fun x _ ↦ ⟨isCompact_closedBall x r, convex_closedBall x r⟩

end HadwigerEuler
